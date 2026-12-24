# Ordinary Chowla correlations of all orders

**Vlado Vojdanovski**

For every nonempty fixed finite set $S$ of distinct nonnegative integers, the Lean formalization proves unconditionally

$$
\lim_{N\to\infty}\frac1N\sum_{n=1}^{N}\prod_{h\in S}\lambda(n+h)=0
$$

The limit runs through **all positive integer cutoffs**. Here $\lambda(n)=(-1)^{\Omega(n)}$, where $\Omega(n)$ counts prime factors with multiplicity.

The [paper](paper/chowla.pdf) gives the mathematical argument, with local uniformity in Appendix A. The [Challenge](Challenge.lean) states the three correlation results and two local results in Mathlib notation. The [Solution](Solution.lean) applies the proof assembled in [the correlation theorem](LeanPool/OrdinaryChowla/Correlations.lean).

The [literature discussion on page 2](paper/chowla.pdf#page=2) places the result alongside the logarithmic and almost-all-scale theorems of Tao and Tao–Teräväinen. Here the average is ordinary and the limit holds through all cutoffs. Chowla’s Problem 57 also concerns higher-degree polynomials. We treat products of linear factors.

## What the theorems say

* **`OrdinaryChowla.shifts`** is the limit above. A finite set enforces distinctness. It can contain zero and has no upper bound on its size. The empty product would have mean one.
* **`OrdinaryChowla.patterns`** counts starts $1\le n\le N$ at which $\lambda(n+h)=\varepsilon_h$ for every $h\in S$. For each assignment of signs the count divided by $N$ tends to $2^{-|S|}$. The proof expands the pattern indicator and uses the first result on every nonempty subset.
* **`OrdinaryChowla.affine`** replaces $n+h$ by $k\ge1$ fixed forms $a_i n+b_i$ with $a_i$ a positive integer and $b_i$ any integer. Their rational roots must be pairwise distinct. At each form one chooses either $\lambda$ or an odd positive power of the Möbius function $\mu$. One can multiply by any number of additional positive even powers of $\mu$ on positive-slope integral affine forms and by a fixed periodic complex function of $n$ with a positive integer period. The additional forms can coincide with each other or with the original forms. The resulting ordinary mean tends to zero.

In the affine statement, applying `Int.toNat` sends nonpositive arguments to zero. Both arithmetic functions vanish at zero, so the corresponding terms contribute zero. This is the omission convention of Theorem 1. Every parameter other than the cutoff is fixed. No rate of convergence or uniformity over a growing set of shifts is asserted.

The [real-cutoff corollary](LeanPool/OrdinaryChowla/Paper/RealCutoffs.lean) divides by $x$ and sums up to $\lfloor x\rfloor$ for real $x$, using periodic weights on the integers. The [progression corollary](LeanPool/OrdinaryChowla/Paper/Patterns.lean) allows signed shifts and divides the sign count by the actual number of starts in a prescribed residue class. These follow from the shift theorem.

### Appendix on local uniformity

* **`OrdinaryChowla.localCriterion`** proves an unconditional equivalence. The ordinary shift assertion for every nonempty finite set of nonnegative shifts is equivalent to local Gowers uniformity at every fixed integer order $s\ge 2$. Given an error and an order, take $H$ sufficiently large. Then, for all sufficiently large $X$ depending on $H$, the mean of the interval norms on $[n,n+H)$ over $X\le n<2X$ is smaller than the error.
* **`OrdinaryChowla.localUniformity`** proves that this average tends to zero for every choice of integer lengths $H(X)\to\infty$ with $H(X)\le X$ eventually.

Both local results use integer scales $X$ and lengths $H$. The [equivalence with the affine statement](LeanPool/OrdinaryChowla/Paper/Criterion.lean), `Chowla.localUniformity_iff_paperMain`, also includes the mixed Möbius products, periodic weights and real cutoffs, with no GRH premise.

The [public interval norm](LeanPool/OrdinaryChowla/Paper/Interval.lean) takes all ordered tuples of integer steps and a base point whose $2^s$ vertices lie in $[0,H)$. Negative steps and repeated vertices count. Average the products of the translated signs over **exactly these cubes**, then take the $2^s$-th root. [The normalization proof](LeanPool/OrdinaryChowla/Paper/IntervalComparison.lean) identifies this real expression with the complex Gowers norm used internally.

## Why the result is unconditional

All five [theorems](Solution.lean) have proofs without additional axioms or unproved arithmetic hypotheses. The proof uses Dirichlet GRH. The [included proof of GRH](LeanPool/GeneralizedRiemannHypothesis/Main.lean) establishes that Dirichlet L-functions do not vanish to the right of the critical line, apart from the principal pole. The [correlation proof](LeanPool/OrdinaryChowla/Correlations.lean) applies this theorem to both [the prime counts](LeanPool/OrdinaryChowla/Ladder/ThetaGRH.lean) and [the terminal estimate](LeanPool/OrdinaryChowla/Terminal/Proof.lean). The local equivalence is independent of these estimates.

[Comparator](comparator.json) checks all five statements and their definitions, including the interval norm. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The five `sorry` placeholders in [Challenge.lean](Challenge.lean) specify the comparison targets. Neither the proof library nor the solution imports the challenge.

## Reading the Lean argument

The [proof guide](PROOF.md) follows the argument from ordinary averages to the estimates on polynomial nilsequences and back. Lean uses finite estimates at a cutoff and ultrafilter limits to implement the limiting law of the manuscript. The formalization treats fixed families of tests. Stronger auxiliary bounds in the paper for varying families are outside its scope. For $k$ distinct shifts the Lean proof takes order $\max(k,2)$. The sharper single-order consequence $k\le s+1$ in Theorem 2 is outside the comparison. The nilsequence corollary in [the appendix code](LeanPool/OrdinaryChowla/Paper/Lengths.lean) uses the specified rational models and complexity convention.

## Reproducing the checks

The project pins Lean 4.36.0 and Mathlib in [lean-toolchain](lean-toolchain), [lakefile.toml](lakefile.toml) and [lake-manifest.json](lake-manifest.json). With the pinned Lean toolchain available, run

```sh
lake exe cache get
lake build Challenge Solution
python3 scripts/check-axioms.py
```

The last command checks the transitive axiom reports for the seven cube and norm definitions and all five solution theorems. A Linux host with the sandbox requirements for Lake can run the comparison with

```sh
lake comparator --config comparator.json
```

## Sources, authorship and review

Vlado Vojdanovski directed the investigation and selected the sources and scope. OpenAI Codex agents developed the argument, wrote the manuscript and documentation, adapted the dependencies and formalized the proofs. The agents compared the statements with the manuscript and checked the axiom dependencies. Independent human review and priority have not been established.

The [project record](formalization.yaml) gives the source relationships and scope. This repository includes the [Lean Pool Chowla development](https://github.com/LeanPool/lean-pool/tree/cf3dae2822b58b5cf07efde9993b35e4ab8b2a11/LeanPool/OrdinaryChowla) and the [Lean Pool port of compact GRH](https://github.com/LeanPool/lean-pool/tree/cf3dae2822b58b5cf07efde9993b35e4ab8b2a11/LeanPool/GeneralizedRiemannHypothesis). All imported Lean Pool files are included in the source tree. The only direct package dependency is Mathlib.

* Levent Alpöge proved GRH with Claude. Luke Sernau and colleagues at Anthropic produced the [compact formalization](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact). See the [GRH notice](THIRD_PARTY/GRH/NOTICE), the [Mathlib attribution](THIRD_PARTY/GRH/ATTRIBUTION.md) and the [Lean Pool credits](THIRD_PARTY/LeanPool/GRH.md).
* In the compact proof, the [scale estimates](LeanPool/GeneralizedRiemannHypothesis/New/Data/Magnitudes.lean) use smaller coefficients for routine comparisons and the full hypotheses for the largest exponents. This adapts the approach in [Dharmavati213’s patch](https://github.com/leanprover-community/riemann-hypothesis/pull/8358) for the [replay issue reported by Deicyde](https://github.com/leanprover-community/riemann-hypothesis/issues/7560).
* The [orbit sum](LeanPool/GeneralizedRiemannHypothesis/New/Filling/CrudeEnergy.lean) and [finite sieve](LeanPool/GeneralizedRiemannHypothesis/New/Filling/FiniteSystem.lean) separate group and integral identities from their arithmetic applications. The [power series calculation](LeanPool/GeneralizedRiemannHypothesis/Lib/CM/LocalHeight/IsogenyIntegrality.lean) uses explicit cancellation as in the [readable GRH proof](https://github.com/leanprover-community/riemann-hypothesis/blob/c86c90cb21b7f04f428854e34fdda3193becf62b/src/Lib/CM/Integrality/IsogenyIntegrality.lean#L100-L121).
* The [progressions modules](LeanPool/OrdinaryChowla/Progressions) adapt OpenAI’s quantitative inverse theorem and nilsequence estimates. See the [source information](THIRD_PARTY/OAI/README.md).
* The [analytic bridge](LeanPool/OrdinaryChowla/ErdosGRH/Bridge) adapts Rahil Banthia’s explicit-formula estimates. The [notice](THIRD_PARTY/ErdosGRH/NOTICE) records earlier contributions.

This project uses the [Apache License 2.0](LICENSE).
