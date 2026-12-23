/-
Copyright (c) 2026 OpenAI, Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Vlado Vojdanovski
-/
-- Cube definitions adapted from openai/math for the standalone statement.
-- Upstream revision: 0a7d702ba75db81ba09de7600adeefcd637588c1.

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Nat.Periodic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Ring.Periodic

/-!
# Ordinary Chowla correlations of all orders

The averages run over $1 \le n \le N$ at every positive integer cutoff.
All shifts, forms, exponents and periodic weights stay fixed as $N$ grows.
The sums have no logarithmic weights. The final two results concern local
Gowers uniformity on integer intervals.
-/

@[expose] public section
open scoped BigOperators

namespace OAI.Erdos3

variable {H : Type*} [AddCommGroup H]

/-- Sum of the increments selected by the vertex. -/
def cubeShift {j : ℕ} (hs : Fin j → H) (ω : Fin j → Bool) : H :=
  ∑ i, if ω i then hs i else 0

variable {A : Type*} [AddCommGroup A]

/-- The point selected by a Boolean vertex of a cube with increments and a base point. -/
abbrev cubeVertex {j : ℕ} (p : (Fin j → A) × A) (ω : Fin j → Bool) : A :=
  p.2 + cubeShift p.1 ω

/-- Base point and increments whose cube has every vertex in `Q`. -/
abbrev SupportedCube (j : ℕ) (Q : Set A) :=
  {p : (Fin j → A) × A // ∀ ω : Fin j → Bool, p.2 + cubeShift p.1 ω ∈ Q}

end OAI.Erdos3

namespace OrdinaryChowla

/-- Integer interval from zero to `H` with the upper endpoint excluded. -/
abbrev intervalWindow (H : ℕ) : Finset ℤ := Finset.Ico 0 H

/-- The vertex of an integer cube with steps `p.1` and base point `p.2`. -/
def vertex {s : ℕ} (p : (Fin s → ℤ) × ℤ) (ω : Fin s → Bool) : ℤ :=
  OAI.Erdos3.cubeVertex p ω

/-- All ordered cubes contained in the integer interval [0,H).
Steps can be negative or zero, and repeated vertices are retained. -/
abbrev Cube (s H : ℕ) := OAI.Erdos3.SupportedCube s (intervalWindow H : Set ℤ)

end OrdinaryChowla

noncomputable section

namespace OrdinaryChowla

/-- The interval Gowers norm of Liouville on [n,n+H). The sum is over a
finite type. It is divided by the exact number of supported cubes before
the 2^s-th root is taken. Conjugation has no effect on real signs. -/
def intervalNorm (s H n : ℕ) : ℝ :=
  ((∑' p : Cube s H, ∏ ω, (ArithmeticFunction.liouville (n + (vertex p.val ω).toNat) : ℝ)) /
    Nat.card (Cube s H)) ^ (((2 ^ s : ℕ) : ℝ)⁻¹)

end OrdinaryChowla

end

open Filter ArithmeticFunction
open scoped Topology

namespace OrdinaryChowla

/-- The ordinary Chowla conjecture for the Liouville function at all finite orders. -/
theorem shifts (s : Finset ℕ) (hs : s.Nonempty) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, ∏ h ∈ s, (liouville (n + 1 + h) : ℝ)) / (N : ℝ))
      atTop (𝓝 0) := by
  sorry

/-- Any pattern of signs at distinct shifts has the predicted natural density. -/
theorem patterns (s : Finset ℕ) (hs : s.Nonempty) (ε : ℕ → ℤ)
    (hε : ∀ h ∈ s, ε h = 1 ∨ ε h = -1) :
    Tendsto (fun N : ℕ =>
      (((Finset.range N).filter fun n => ∀ h ∈ s, liouville (n + 1 + h) = ε h).card : ℝ) /
        (N : ℝ)) atTop (𝓝 (((2 : ℝ) ^ s.card)⁻¹)) := by
  sorry

/-- The affine form, with a fixed periodic weight, optional odd Möbius powers in place
of Liouville factors and any number of additional positive even Möbius powers.
The `k` main forms have pairwise distinct rational roots. The extra `m` forms only need
positive slopes. Nonpositive arguments contribute zero by `Int.toNat` and the value
of the arithmetic functions at zero. -/
theorem affine {k m : ℕ} (hk : 0 < k) (a : Fin k → ℕ) (b : Fin k → ℤ)
    (ha : ∀ i, 0 < a i)
    (hab : ∀ i j, i ≠ j → (a i : ℤ) * b j ≠ (a j : ℤ) * b i)
    (s : Finset (Fin k)) (r : Fin k → ℕ) (hr : ∀ i ∈ s, Odd (r i))
    (a' : Fin m → ℕ) (b' : Fin m → ℤ) (ha' : ∀ j, 0 < a' j)
    (e : Fin m → ℕ) (he : ∀ j, Even (e j)) (hepos : ∀ j, 0 < e j)
    (c : ℕ → ℂ) (d : ℕ) (hd : 0 < d) (hc : Function.Periodic c d) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, c (n + 1) *
        (∏ i, if i ∈ s then
          (moebius (((a i : ℤ) * (n + 1 : ℕ) + b i).toNat) : ℂ) ^ r i
        else (liouville (((a i : ℤ) * (n + 1 : ℕ) + b i).toNat) : ℂ)) *
        ∏ j, (moebius (((a' j : ℤ) * (n + 1 : ℕ) + b' j).toNat) : ℂ) ^ e j) /
      (N : ℂ)) atTop (𝓝 0) := by
  sorry

/-! ## Appendix. Local uniformity -/

/-- In the integer formulation, the threshold for `X` can depend on `H`.
The equivalence itself uses no estimate for Dirichlet L-functions. -/
theorem localCriterion :
    (∀ S : Finset ℕ, S.Nonempty →
      Tendsto (fun N : ℕ =>
        (∑ n ∈ Finset.range N, ∏ h ∈ S, (liouville (n + 1 + h) : ℝ)) / (N : ℝ))
        atTop (𝓝 0)) ↔
    (∀ s : ℕ, 2 ≤ s → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ H : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
        (∑ n ∈ Finset.Ico X (2 * X), intervalNorm s H n) / (X : ℝ) < ε) := by
  sorry

/-- Local uniformity at every growing length. The starts run through
the integers X ≤ n < 2X and the length H(X) may vary arbitrarily subject
to H(X) tending to infinity and eventually being at most X. -/
theorem localUniformity (s : ℕ) (hs : 2 ≤ s)
    (H : ℕ → ℕ) (hg : Tendsto H atTop atTop) (hle : ∀ᶠ X in atTop, H X ≤ X) :
    Tendsto (fun X : ℕ =>
      (∑ n ∈ Finset.Ico X (2 * X), intervalNorm s (H X) n) / (X : ℝ))
      atTop (𝓝 0) := by
  sorry

end OrdinaryChowla
