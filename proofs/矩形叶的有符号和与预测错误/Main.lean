import Mathlib

-- Formalized with Codex assistance.
theorem OG.Sb990495f1efbf5c2cde4109467b66453 :
    ∀ (X I : Type) [Fintype X] [DecidableEq X] [Fintype I] (S T : I → Finset X), ∀ (H : X → X → ℤ) (s : I → ℤ), (∀ x y, H x y ^ 2 = 1) → (∀ i, s i ^ 2 = 1) → ∀ i, (s i * (∑ x ∈ S i, ∑ y ∈ T i, H x y)) = ((S i).card : ℤ) * (T i).card - 2 * (∑ x ∈ S i, ∑ y ∈ T i, (if H x y = s i then (0 : ℤ) else 1)) := by
  intro X I _ _ _ S T H s signs labels i
  -- A correct prediction contributes 1. A mistake reduces this contribution by 2.
  have cell (x y : X) :
      s i * H x y = 1 - 2 * (if H x y = s i then (0 : ℤ) else 1) := by
    have square : H x y ^ 2 = s i ^ 2 := (signs x y).trans (labels i).symm
    by_cases h : H x y = s i
    · rw [ite_eq_left h, h, ← sq, labels i]
      norm_num
    · have hn : H x y = -s i := (sq_eq_sq_iff_eq_or_eq_neg.mp square).resolve_left h
      rw [ite_eq_right h, hn, mul_neg, ← sq, labels i]
      norm_num
  simp only [Finset.mul_sum, cell, Finset.sum_sub_distrib]
  simp
