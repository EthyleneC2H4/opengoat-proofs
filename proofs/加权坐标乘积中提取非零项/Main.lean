import Mathlib

-- Formalized with Codex assistance.
theorem OG.Sba9d97c0ffcbec4dfcc6d3d736a73094 :
    ∀ (I T X K : Type) [Fintype I] [Fintype T] [DecidableEq T] [Fintype X]
      [Field K] (a : I) (c : I → K) (E : T → X → I → K) (w : T → X → K),
      c a ≠ 0 → (∀ t, (∑ x, w t x * E t x a) = 1) →
      (∀ i, i ≠ a → ∃ t, (∑ x, w t x * E t x i) = 0) →
      ∃ f : T → X, (∑ i, c i * ∏ t, E t (f t) i) ≠ 0 := by
  intro I T X K _ _ _ _ _ a c E w ha one off
  classical
  by_contra! hz
  have h : (∑ i, c i * ∏ t, ∑ x, w t x * E t x i) = c a := by
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
    · simp [one]
    · intro i _ hne
      obtain ⟨t, ht⟩ := off i hne
      rw [Finset.prod_eq_zero (Finset.mem_univ t) ht, mul_zero]
  apply ha
  rw [← h]
  simp_rw [Fintype.prod_sum (κ := fun _ : T => X), Finset.mul_sum, Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro f _
  have eq := congrArg (fun y => (∏ t, w t (f t)) * y) (hz f)
  rw [mul_zero, Finset.mul_sum] at eq
  rw [← eq]
  apply Finset.sum_congr rfl
  intro i _
  ring
