module

public import Chowla

/-! # Ordinary Chowla, sign patterns and affine forms under Dirichlet GRH -/

public section
open Filter ArithmeticFunction
open scoped Topology
namespace OrdinaryChowla

/-- The ordinary Chowla conjecture for the Liouville function at all finite orders. -/
theorem shifts (hGRH : Chowla.DirichletGRH) (s : Finset ℕ) (hs : s.Nonempty) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, ∏ h ∈ s, (liouville (n + 1 + h) : ℝ)) / (N : ℝ))
      atTop (𝓝 0) := by
  exact (Chowla.shift_chowla hGRH).target_shifts s hs

/-- Any pattern of signs at distinct shifts has the predicted natural density. -/
theorem patterns (hGRH : Chowla.DirichletGRH) (s : Finset ℕ) (hs : s.Nonempty) (ε : ℕ → ℤ)
    (hε : ∀ h ∈ s, ε h = 1 ∨ ε h = -1) :
    Tendsto (fun N : ℕ =>
      (((Finset.range N).filter fun n => ∀ h ∈ s, liouville (n + 1 + h) = ε h).card : ℝ) /
        (N : ℝ)) atTop (𝓝 (((2 : ℝ) ^ s.card)⁻¹)) := by
  exact (Chowla.shift_chowla hGRH).target_patterns s hs ε hε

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
  exact (Chowla.shift_chowla hGRH).target_affine hk a b ha hab s r hr a' b' ha' e he hepos c d hd hc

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
  exact Chowla.shiftChowla_iff_localUniformity.trans Chowla.intervalLocal_iff.symm

/-- Local uniformity at every growing length. The starts run through
the integers X ≤ n < 2X and the length H(X) may vary arbitrarily subject
to H(X) tending to infinity and eventually being at most X. -/
theorem localUniformity (hGRH : Chowla.DirichletGRH) (s : ℕ) (hs : 2 ≤ s)
    (H : ℕ → ℕ) (hg : Tendsto H atTop atTop) (hle : ∀ᶠ X in atTop, H X ≤ X) :
    Tendsto (fun X : ℕ =>
      (∑ n ∈ Finset.Ico X (2*X), intervalNorm s (H X) n) / (X : ℝ))
      atTop (𝓝 0) := by
  exact (Chowla.all_lengths hGRH).interval s hs H hg hle

end OrdinaryChowla
