import Mathlib

-- Formalized with Codex assistance.
theorem OG.Sed4d083d7d1708b9428c0aa2143bfe82 :
    ∀ (n : ℕ) (v t b : ℕ → ℕ), v 0 = b 0 → t 0 = 0 → (∀ i, i ≤ n → b i ≤ 1) → (∀ i, i < n → v (i+1) = v i + b (i+1) ∧ t (i+1) = t i + (if b i = b (i+1) then 0 else 1)) → t n + b n ≤ 2 * v n := by
  intro n v t b hv ht _ step
  have bound (i : ℕ) (hi : i ≤ n) : t i + b i ≤ 2 * v i := by
    induction i with
    | zero => rw [ht, hv]; omega
    | succ i ih =>
      obtain ⟨hv', ht'⟩ := step i hi
      have prev := ih (Nat.le_of_succ_le hi)
      rw [ht', hv']
      by_cases h : b i = b (i + 1)
      · rw [ite_eq_left h]
        omega
      · rw [ite_eq_right h]
        omega
  exact bound n le_rfl
