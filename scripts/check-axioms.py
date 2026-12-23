"""Ask Lean for the transitive axiom dependencies of the compared declarations."""
import json
from pathlib import Path
import re
import subprocess
import tempfile


def main():
    root = Path(__file__).resolve().parents[1]
    config = json.loads((root / "comparator.json").read_text())
    standard = {"propext", "Classical.choice", "Quot.sound"}
    if set(config["permitted_axioms"]) != standard:
        raise SystemExit("Unexpected Comparator axiom policy")

    module = config["solution_module"]
    if config.get("definition_names"):
        raise SystemExit("Comparator must check every definition body")
    fixed_definitions = [
        "OAI.Erdos3.cubeShift", "OAI.Erdos3.cubeVertex", "OAI.Erdos3.SupportedCube",
        "OrdinaryChowla.intervalWindow", "OrdinaryChowla.vertex", "OrdinaryChowla.Cube",
        "OrdinaryChowla.intervalNorm",
    ]
    names = fixed_definitions + config["theorem_names"]
    if not all(re.fullmatch(r"[A-Za-z0-9_.]+", name) for name in [module, *names]):
        raise SystemExit("Expected plain Lean names")

    subprocess.run(["lake", "build", module], cwd=root, check=True)
    with tempfile.TemporaryDirectory() as directory:
        audit = Path(directory) / "Audit.lean"
        audit.write_text(
            f"module\nimport {module}\n"
            + "".join(f"#print axioms {name}\n" for name in names),
            encoding="utf-8",
        )
        result = subprocess.run(
            ["lake", "env", "lean", str(audit)], cwd=root,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        )
    print(result.stdout, end="")
    result.check_returncode()
    for name in names:
        if f"'{name}' does not depend on any axioms" in result.stdout:
            continue
        report = re.search(
            rf"'{re.escape(name)}' depends on axioms:\s*\[([^\]]*)\]", result.stdout
        )
        if not report:
            raise SystemExit(f"Missing Lean axiom report for {name}")
        extra = {s.strip() for s in report[1].split(",") if s.strip()} - standard
        if extra:
            raise SystemExit(f"Unexpected axiom dependencies of {name} {sorted(extra)}")


if __name__ == "__main__":
    main()
