import Mathlib

-- Formalized with Codex assistance.
theorem OG.S07e244eda121bed6eeda220dd498e68e :
    let D := (fun i j : Fin 4 => if i = j ∨ (i = 1 ∧ j = 0) ∨ (i = 3 ∧ (j = 0 ∨ j = 1)) then (1 : ℚ) else 0); ∀ e : ℚ, (∃ A : Fin 4 → Fin 4 → ℚ, (∀ i j, |A i j - D i j| ≤ e) ∧ (∃ u v w f g h : Fin 4 → ℚ, ∀ i j, A i j = u i*f j + v i*g j + w i*h j)) ↔ 1/6 ≤ e := by
  intro D e
  constructor
  · rintro ⟨A, err, u, v, w, f, g, h, factor⟩
    -- The three right factors have a common nonzero null vector.
    let T : Matrix (Fin 3) (Fin 4) ℚ := Matrix.of ![f, g, h]
    have small : T.mulVecLin.ker ≠ ⊥ :=
      LinearMap.ker_ne_bot_of_finrank_lt (by simp)
    obtain ⟨z, hz, nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot small
    have null : ∀ i, ∑ j, T i j * z j = 0 := fun i =>
      congrFun (LinearMap.mem_ker.mp hz) i
    have kills (i : Fin 4) : ∑ j, A i j * z j = 0 := by
      have hf : ∑ j, f j * z j = 0 := null 0
      have hg : ∑ j, g j * z j = 0 := null 1
      have hh : ∑ j, h j * z j = 0 := null 2
      simp_rw [factor, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hf, hg, hh]
      ring
    let N := ∑ j, |z j|
    have pos : 0 < N := by
      obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
      exact Finset.sum_pos' (fun i _ => abs_nonneg (z i))
        ⟨j, Finset.mem_univ _, abs_pos.mpr hj⟩
    have bound (i : Fin 4) : |∑ j, D i j * z j| ≤ e * N := by
      calc
        _ = |∑ j, (D i j - A i j) * z j| := by
          simp only [sub_mul, Finset.sum_sub_distrib, kills i, sub_zero]
        _ ≤ ∑ j, |(D i j - A i j) * z j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ e * N := by
          unfold N
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul, abs_sub_comm]
          exact mul_le_mul_of_nonneg_right (err i j) (abs_nonneg _)
    have h0 := bound 0
    have h1 := bound 1
    have h2 := bound 2
    have h3 := bound 3
    norm_num [D, Fin.sum_univ_four] at h0 h1 h2 h3
    have d1 : |z 1| ≤ 2 * (e*N) := by
      have a := abs_sub (z 0 + z 1) (z 0)
      rw [add_sub_cancel_left] at a
      linarith only [a,h0,h1]
    have d3 : |z 3| ≤ 2 * (e*N) := by
      have a := abs_sub (z 0 + z 1 + z 3) (z 0 + z 1)
      rw [add_sub_cancel_left] at a
      linarith only [a,h1,h3]
    have total : N = |z 0| + |z 1| + |z 2| + |z 3| := Fin.sum_univ_four _
    exact le_of_mul_le_mul_right (by linarith only [total,h0,d1,h2,d3]) pos
  · intro he
    -- D z = (1,-1,1,1) for z = (1,-2,1,2). Correct each entry by ±1/6.
    let s : Fin 4 → ℚ := ![1,-1,1,1]
    let A : Fin 4 → Fin 4 → ℚ := fun i j => D i j - s i * s j / 6
    refine ⟨A, ?_, (fun i => A i 1), (fun i => A i 2), (fun i => A i 3),
      ![2,1,0,0], ![-1,0,1,0], ![-2,0,0,1], ?_⟩
    · intro i j
      apply le_trans _ he
      dsimp only [A]
      rw [sub_right_comm, sub_self, zero_sub, abs_neg]
      fin_cases i <;> fin_cases j <;> norm_num [s]
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [A,D,s]
