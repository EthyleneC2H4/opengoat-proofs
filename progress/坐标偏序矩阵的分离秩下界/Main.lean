import Mathlib

-- Formalized with Codex assistance.
theorem OG.S1b76e89ed38c54bdba336abf813ba611 :
    ∀ (k m : ℕ) (T : (Fin m → Fin k) → (Fin m → Fin k) → ℤ), (∀ x, T x x ≠ 0) → (∀ x y, (∃ i, y i < x i) → T x y = 0) → ∀ (n : ℕ) (A B : Fin n → (Fin m → Fin k) → ℤ), (∀ x y, T x y = ∑ j : Fin n, A j x * B j y) → k ^ m ≤ n := by
  intro k m T diag vanish n A B fact
  classical
  let X := Fin m → Fin k
  let R : Matrix (Fin n) X ℚ := Matrix.of fun i x => (B i x : ℚ)
  have inject : Function.Injective R.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    by_contra nz
    let support := Finset.univ.filter fun i => z i ≠ 0
    obtain ⟨i, hi⟩ := Function.ne_iff.mp nz
    obtain ⟨x, hx, hmax⟩ := Finset.exists_maximal
      (s := support) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    have zero : (∑ y : X, (T x y : ℚ) * z y) = 0 := by
      simp_rw [fact, Int.cast_sum, Int.cast_mul, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro j _
      rw [← Finset.mul_sum]
      have e : (∑ y : X, (B j y : ℚ) * z y) = 0 := congrFun hz j
      rw [e, mul_zero]
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)] at zero
    · exact (mul_ne_zero (Int.cast_ne_zero.mpr (diag x)) (Finset.mem_filter.mp hx).2) zero
    · intro y _ hne
      by_cases hy : z y = 0
      · rw [hy, mul_zero]
      have hn : ¬ x ≤ y := fun le =>
        hne (le_antisymm (hmax (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩) le) le)
      have lt : ∃ j, y j < x j := by
        by_contra! h
        exact hn h
      rw [vanish x y lt, Int.cast_zero, zero_mul]
  have le := LinearMap.finrank_le_finrank_of_injective inject
  simpa [X, Fintype.card_fun] using le
