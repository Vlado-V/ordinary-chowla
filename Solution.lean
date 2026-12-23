/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Paper.Interval
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Nat.Periodic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Int.ModEq
import LeanPool.OrdinaryChowla.Correlations

/-!
# Ordinary Chowla correlations of all orders

The averages run over $1 \le n \le N$ at every positive integer cutoff.
All shifts, forms, exponents and periodic weights stay fixed as $N$ grows.
The sums have no logarithmic weights. The final two results concern local
Gowers uniformity on integer intervals.
-/

public section

open Filter ArithmeticFunction
open scoped Topology

namespace OrdinaryChowla

/-- The ordinary Chowla conjecture for the Liouville function at all finite orders. -/
theorem shifts (s : Finset ℕ) (hs : s.Nonempty) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, ∏ h ∈ s, (liouville (n + 1 + h) : ℝ)) / (N : ℝ))
      atTop (𝓝 0) :=
  Chowla.shift_chowla s hs

/-- Any pattern of signs at distinct shifts has the predicted natural density. -/
theorem patterns (s : Finset ℕ) (hs : s.Nonempty) (ε : ℕ → ℤ)
    (hε : ∀ h ∈ s, ε h = 1 ∨ ε h = -1) :
    Tendsto (fun N : ℕ =>
      (((Finset.range N).filter fun n => ∀ h ∈ s, liouville (n + 1 + h) = ε h).card : ℝ) /
        (N : ℝ)) atTop (𝓝 (((2 : ℝ) ^ s.card)⁻¹)) :=
  Chowla.shift_chowla.target_patterns s hs ε hε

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
      (N : ℂ)) atTop (𝓝 0) :=
  Chowla.shift_chowla.target_affine hk a b ha hab s r hr a' b' ha' e he hepos c d hd hc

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
        (∑ n ∈ Finset.Ico X (2 * X), intervalNorm s H n) / (X : ℝ) < ε) :=
  Chowla.shiftChowla_iff_localUniformity.trans Chowla.intervalLocal_iff.symm

/-- Local uniformity at every growing length. The starts run through
the integers X ≤ n < 2X and the length H(X) may vary arbitrarily subject
to H(X) tending to infinity and eventually being at most X. -/
theorem localUniformity (s : ℕ) (hs : 2 ≤ s)
    (H : ℕ → ℕ) (hg : Tendsto H atTop atTop) (hle : ∀ᶠ X in atTop, H X ≤ X) :
    Tendsto (fun X : ℕ =>
      (∑ n ∈ Finset.Ico X (2 * X), intervalNorm s (H X) n) / (X : ℝ))
      atTop (𝓝 0) :=
  Chowla.all_lengths.interval s hs H hg hle

end OrdinaryChowla
