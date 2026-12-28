import Mathlib

-- R7: turn a nonzero scalar Gram matrix into a rank certificate.
-- Local lemma, developed with Codex assistance.
namespace WalshReview
theorem rank_from_gram {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℚ) (c : ℚ) (hc : c ≠ 0)
    (h : ∀ i j, (∑ a, T i a * T j a) = if i = j then c else 0) :
    T.rank = Fintype.card ι := by
  have gram : T * T.transpose = c • (1 : Matrix ι ι ℚ) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, h, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have bound := Matrix.rank_mul_le_left T T.transpose
  rw [gram, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc),
    Matrix.rank_one] at bound
  exact le_antisymm T.rank_le_card_width bound
end WalshReview


theorem OG.S9dfa24b9c922d1d9adfced16122b5235 :
    ∀ (k : ℕ) (table : Matrix (Fin k → Bool) (Fin k → Bool) ℚ), (∀ row other, (∑ col, table row col * table other col) = if row = other then (2 : ℚ)^k else 0) → table.rank = 2^k := by
  intro k table gram
  have hf := WalshReview.rank_from_gram table ((2 : ℚ)^k) (by positivity) gram
  simpa [Fintype.card_fun] using hf
