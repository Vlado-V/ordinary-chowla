/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

This file was modified.
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation

public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Analysis.Complex.Basic
-- Match the instance of TopologicalSpace ℂ used in the affine limit.
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Ring.Periodic

/-!
# Ordinary Chowla correlations of all orders

Dirichlet GRH is the only additional arithmetic hypothesis. The local
criterion in the appendix is unconditional. The ordinary sums run over
the first N positive integers. The shifts, forms, exponents and periodic
function are fixed as N tends to infinity. There is no logarithmic averaging
or excluded set of cutoffs. Both arithmetic functions take value zero at
zero. Applying Int.toNat to a negative argument therefore omits that term,
which affects only a finite initial segment.
-/

@[expose] public section
noncomputable section
namespace Chowla
namespace GRH

open scoped Classical

/-- Trivial zeros for a primitive character. In modulus one these are
the negative even integers. Otherwise they are the negative odd integers
for an odd character and the nonpositive even integers for an even character. -/
def trivialZeros {q : ℕ} (χ : DirichletCharacter ℂ q) : Set ℤ :=
  if q = 1 then {-2 * (n + 1) | (n : ℕ) } else
    if χ.Odd then { -2 * n - 1 | (n : ℕ) } else
      { - 2 * n | (n : ℕ) }

end GRH

/-- Every nontrivial zero of the Dirichlet L-function of a primitive
character of positive modulus has real part one half. This is the statement
of `OAI.NumberTheory.GRH.generalized_riemann_hypothesis`. -/
def DirichletGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (_ : χ.IsPrimitive) (s : ℂ) (_ : χ.LFunction s = 0)
    (_ : s ∉ Int.cast '' GRH.trivialZeros χ), s.re = 1 / 2

end Chowla

namespace OrdinaryChowla

/-- The vertex of an integer cube with steps `p.1` and base point `p.2`. -/
def vertex {s : ℕ} (p : (Fin s → ℤ) × ℤ) (ω : Fin s → Bool) : ℤ :=
  p.2 + ∑ i, if ω i then p.1 i else 0

/-- All ordered cubes contained in the integer interval [0,H).
Steps can be negative or zero, and repeated vertices are retained. -/
abbrev Cube (s H : ℕ) :=
  {p : (Fin s → ℤ) × ℤ // ∀ ω, vertex p ω ∈ Finset.Ico 0 (H : ℤ)}

/-- The interval Gowers norm of Liouville on [n,n+H). The sum is over a
finite type. It is divided by the exact number of supported cubes before
the 2^s-th root is taken. Conjugation has no effect on real signs. -/
def intervalNorm (s H n : ℕ) : ℝ :=
  ((∑' p : Cube s H, ∏ ω, (ArithmeticFunction.liouville (n + (vertex p.val ω).toNat) : ℝ)) /
    Nat.card (Cube s H)) ^ (((2 ^ s : ℕ) : ℝ)⁻¹)

end OrdinaryChowla

open Filter ArithmeticFunction
open scoped Topology
namespace OrdinaryChowla

/-- The ordinary Chowla conjecture for the Liouville function at all finite orders. -/
theorem shifts (hGRH : Chowla.DirichletGRH) (s : Finset ℕ) (hs : s.Nonempty) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, ∏ h ∈ s, (liouville (n + 1 + h) : ℝ)) / (N : ℝ))
      atTop (𝓝 0) := by
  sorry

/-- Any pattern of signs at distinct shifts has the predicted natural density. -/
theorem patterns (hGRH : Chowla.DirichletGRH) (s : Finset ℕ) (hs : s.Nonempty) (ε : ℕ → ℤ)
    (hε : ∀ h ∈ s, ε h = 1 ∨ ε h = -1) :
    Tendsto (fun N : ℕ =>
      (((Finset.range N).filter fun n => ∀ h ∈ s, liouville (n + 1 + h) = ε h).card : ℝ) /
        (N : ℝ)) atTop (𝓝 (((2 : ℝ) ^ s.card)⁻¹)) := by
  sorry

/-- The affine form, with a fixed periodic weight, optional odd Möbius powers in place
of Liouville factors and any number of additional positive even Möbius powers.
The k main forms have pairwise distinct rational roots. The extra m forms are unrestricted
apart from having positive leading coefficients. -/
theorem affine (hGRH : Chowla.DirichletGRH) {k m : ℕ} (hk : 0 < k) (a : Fin k → ℕ) (b : Fin k → ℤ)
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

/-- The ordinary shift assertion is equivalent to iterated local Gowers
uniformity. In the right-hand condition the threshold for X can depend on H.
Neither direction assumes a Riemann hypothesis. -/
theorem localCriterion :
    (∀ S : Finset ℕ, S.Nonempty →
      Tendsto (fun N : ℕ =>
        (∑ n ∈ Finset.range N, ∏ h ∈ S, (liouville (n + 1 + h) : ℝ)) / (N : ℝ))
        atTop (𝓝 0)) ↔
    (∀ s : ℕ, 2 ≤ s → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ H : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
        (∑ n ∈ Finset.Ico X (2*X), intervalNorm s H n) / (X : ℝ) < ε) := by
  sorry

/-- Local uniformity at every growing length. The starts run through
the integers X ≤ n < 2X and the length H(X) may vary arbitrarily subject
to H(X) tending to infinity and eventually being at most X. -/
theorem localUniformity (hGRH : Chowla.DirichletGRH) (s : ℕ) (hs : 2 ≤ s)
    (H : ℕ → ℕ) (hg : Tendsto H atTop atTop) (hle : ∀ᶠ X in atTop, H X ≤ X) :
    Tendsto (fun X : ℕ =>
      (∑ n ∈ Finset.Ico X (2*X), intervalNorm s (H X) n) / (X : ℝ))
      atTop (𝓝 0) := by
  sorry

end OrdinaryChowla
