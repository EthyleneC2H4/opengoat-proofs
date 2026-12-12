import Mathlib

open scoped BigOperators

-- Formalized with Codex assistance.
private def tailWeight (A : Fin 8 → Fin 8 → ℚ) (cols : Fin 3 → Fin 8) : ℚ :=
  ∑ τ : Equiv.Perm (Fin 3), A 5 (cols (τ 0)) * A 6 (cols (τ 1)) * A 7 (cols (τ 2))

private theorem groupByFirstColumn (A : Fin 8 → Fin 8 → ℚ) (cols : Fin 4 → Fin 8) :
    (∑ σ : Equiv.Perm (Fin 4),
      A 4 (cols (σ 0)) * A 5 (cols (σ 1)) * A 6 (cols (σ 2)) * A 7 (cols (σ 3))) =
    ∑ k : Fin 4, A 4 (cols k) * tailWeight A (fun j => cols (k.succAbove j)) := by
  let e := Equiv.Perm.decomposeFin' (n := 2)
  let weight (σ : Equiv.Perm (Fin 4)) : ℚ :=
    A 4 (cols (σ 0)) * A 5 (cols (σ 1)) * A 6 (cols (σ 2)) * A 7 (cols (σ 3))
  change (∑ σ, weight σ) = _
  calc
    (∑ σ, weight σ) = ∑ pair, weight (e.symm pair) := (e.symm.sum_comp weight).symm
    _ = ∑ k : Fin 4, A 4 (cols k) * tailWeight A (fun j => cols (k.succAbove j)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [tailWeight, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro τ _
      change A 4 (cols (e.symm (k, τ) 0)) *
        A 5 (cols (e.symm (k, τ) (0 : Fin 3).succ)) *
        A 6 (cols (e.symm (k, τ) (1 : Fin 3).succ)) *
        A 7 (cols (e.symm (k, τ) (2 : Fin 3).succ)) = _
      simp only [e, Equiv.Perm.decomposeFin'_symm, Equiv.Perm.decomposeFin'Symm_zero,
        Equiv.Perm.decomposeFin'Symm_succ, mul_assoc]

theorem OG.S4fde1ab5d461ba590d54adc86db57fc4 :
    ∀ (A : Fin 8 → Fin 8 → ℚ),
      (∑ σ : Equiv.Perm (Fin 4),
        A 4 ((![2,3,4,7] : Fin 4 → Fin 8) (σ 0)) *
          A 5 ((![2,3,4,7] : Fin 4 → Fin 8) (σ 1)) *
          A 6 ((![2,3,4,7] : Fin 4 → Fin 8) (σ 2)) *
          A 7 ((![2,3,4,7] : Fin 4 → Fin 8) (σ 3))) =
        A 4 2 * (∑ σ : Equiv.Perm (Fin 3),
          A 5 ((![3,4,7] : Fin 3 → Fin 8) (σ 0)) *
          A 6 ((![3,4,7] : Fin 3 → Fin 8) (σ 1)) *
          A 7 ((![3,4,7] : Fin 3 → Fin 8) (σ 2))) +
        A 4 3 * (∑ σ : Equiv.Perm (Fin 3),
          A 5 ((![2,4,7] : Fin 3 → Fin 8) (σ 0)) *
          A 6 ((![2,4,7] : Fin 3 → Fin 8) (σ 1)) *
          A 7 ((![2,4,7] : Fin 3 → Fin 8) (σ 2))) +
        A 4 4 * (∑ σ : Equiv.Perm (Fin 3),
          A 5 ((![2,3,7] : Fin 3 → Fin 8) (σ 0)) *
          A 6 ((![2,3,7] : Fin 3 → Fin 8) (σ 1)) *
          A 7 ((![2,3,7] : Fin 3 → Fin 8) (σ 2))) +
        A 4 7 * (∑ σ : Equiv.Perm (Fin 3),
          A 5 ((![2,3,4] : Fin 3 → Fin 8) (σ 0)) *
          A 6 ((![2,3,4] : Fin 3 → Fin 8) (σ 1)) *
          A 7 ((![2,3,4] : Fin 3 → Fin 8) (σ 2))) := by
  intro A
  let cols : Fin 4 → Fin 8 := ![2, 3, 4, 7]
  let remaining : Fin 4 → Fin 3 → Fin 8 := ![![3, 4, 7], ![2, 4, 7], ![2, 3, 7], ![2, 3, 4]]
  have removeFirst (k : Fin 4) : (fun j : Fin 3 => cols (k.succAbove j)) = remaining k := by
    funext j
    fin_cases k <;> fin_cases j <;> rfl
  have grouped := groupByFirstColumn A cols
  simp only [removeFirst, Fin.sum_univ_four] at grouped
  simpa [cols, remaining, tailWeight] using grouped
