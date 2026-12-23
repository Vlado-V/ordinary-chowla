module
public import Mathlib.Data.Rat.Cast.OfScientific
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
@[expose] public section
theorem sci1 (x y : ℝ) (h : 1e12 * x ≤ y) (hy : 100 * y ≤ 5) : x ≤ 1 := by grind
theorem sci2 (x y : ℝ) (h : 1e6 * x ≤ y) (hy : 100 * y ≤ 5) : x ≤ 1 := by grind
theorem sci3 (x y : ℝ) (h : 1000 * x ≤ y) (hy : 100 * y ≤ 5) : x ≤ 1 := by grind
theorem sci4 (x y : ℝ) (h : 1000000 * x ≤ y) (hy : 100 * y ≤ 5) : x ≤ 1 := by grind
theorem sci5 (x y : ℝ) (h : 10000 * x ≤ y) (hy : 100 * y ≤ 5) : x ≤ 1 := by grind
theorem sci6 (x y : ℝ) (h : 1e12 * x ≤ y) (hy : 100 * y ≤ 5) : x ≤ 1 := by linarith
theorem sci7 (x y : ℝ) (h : 1e6 * x ≤ y) (hy : 100 * y ≤ 5) : x ≤ 1 := by linarith
