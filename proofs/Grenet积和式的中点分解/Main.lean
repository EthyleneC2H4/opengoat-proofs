import Mathlib

open scoped BigOperators

-- Formalized with Codex assistance.
private theorem midpointFactor (A : Fin 8 → Fin 8 → ℤ)
    (u v : Fin 4 → Fin 8) (columns : Fin 4 ⊕ Fin 4 ≃ Fin 8)
    (hu : ∀ i, columns (Sum.inl i) = u i) (hv : ∀ i, columns (Sum.inr i) = v i) :
    (∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 8))).filter
        (fun σ => ∀ i : Fin 4, σ (Fin.castAdd 4 i) ∈ Set.range u),
      ∏ i : Fin 8, A i (σ i)) =
    (∑ π : Equiv.Perm (Fin 4), ∏ i : Fin 4, A (Fin.castAdd 4 i) (u (π i))) *
    (∑ τ : Equiv.Perm (Fin 4), ∏ i : Fin 4, A (Fin.natAdd 4 i) (v (τ i))) := by
  classical
  let rows : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  have rowsLeft (i : Fin 4) : rows (Sum.inl i) = Fin.castAdd 4 i :=
    finSumFinEquiv_apply_left i
  have rowsRight (i : Fin 4) : rows (Sum.inr i) = Fin.natAdd 4 i :=
    finSumFinEquiv_apply_right i
  let merge (p : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 8) :=
    (rows.symm.trans (Equiv.Perm.sumCongrHom (Fin 4) (Fin 4) p)).trans columns
  have mergeLeft (p) (i : Fin 4) : merge p (Fin.castAdd 4 i) = u (p.1 i) := by
    change columns ((Equiv.Perm.sumCongrHom (Fin 4) (Fin 4) p) (rows.symm (Fin.castAdd 4 i))) = _
    rw [← rowsLeft i, rows.symm_apply_apply]
    exact hu (p.1 i)
  have mergeRight (p) (i : Fin 4) : merge p (Fin.natAdd 4 i) = v (p.2 i) := by
    change columns ((Equiv.Perm.sumCongrHom (Fin 4) (Fin 4) p) (rows.symm (Fin.natAdd 4 i))) = _
    rw [← rowsRight i, rows.symm_apply_apply]
    exact hv (p.2 i)
  let eligible (σ : Equiv.Perm (Fin 8)) : Prop := ∀ i : Fin 4, σ (Fin.castAdd 4 i) ∈ Set.range u
  let assemble (p : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4)) :
      {σ : Equiv.Perm (Fin 8) // eligible σ} :=
    ⟨merge p, fun i => ⟨p.1 i, (mergeLeft p i).symm⟩⟩
  have uniquePair : Function.Injective assemble := by
    intro p q h
    apply Equiv.Perm.sumCongrHom_injective (α := Fin 4) (β := Fin 4)
    apply Equiv.ext
    intro x
    apply columns.injective
    have eval_eq := congrArg
      (fun σ : {σ : Equiv.Perm (Fin 8) // eligible σ} => σ.val (rows x)) h
    simpa [assemble, merge] using eval_eq
  have everyEligible : Function.Surjective assemble := by
    intro σ
    let reindexed : Equiv.Perm (Fin 4 ⊕ Fin 4) := (rows.trans σ.val).trans columns.symm
    have preservesPrefix : Set.MapsTo reindexed
        (Set.range (Sum.inl : Fin 4 → Fin 4 ⊕ Fin 4))
        (Set.range (Sum.inl : Fin 4 → Fin 4 ⊕ Fin 4)) := by
      rintro _ ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := σ.property i
      refine ⟨j, ?_⟩
      change Sum.inl j = columns.symm (σ.val (rows (Sum.inl i)))
      rw [rowsLeft i, ← hj, ← hu j, columns.symm_apply_apply]
    obtain ⟨p, hp⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl preservesPrefix
    refine ⟨p, Subtype.ext ?_⟩
    apply Equiv.ext
    intro i
    change columns ((Equiv.Perm.sumCongrHom (Fin 4) (Fin 4) p) (rows.symm i)) = σ.val i
    rw [hp]
    simp [reindexed]
  let e := Equiv.ofBijective assemble ⟨uniquePair, everyEligible⟩
  let weight (σ : Equiv.Perm (Fin 8)) : ℤ := ∏ i : Fin 8, A i (σ i)
  let prefixWeight (π : Equiv.Perm (Fin 4)) : ℤ :=
    ∏ i : Fin 4, A (Fin.castAdd 4 i) (u (π i))
  let suffixWeight (τ : Equiv.Perm (Fin 4)) : ℤ :=
    ∏ i : Fin 4, A (Fin.natAdd 4 i) (v (τ i))
  change (∑ σ ∈ Finset.univ.filter eligible, weight σ) = (∑ π, prefixWeight π) * ∑ τ, suffixWeight τ
  calc
    _ = ∑ σ : {σ : Equiv.Perm (Fin 8) // eligible σ}, weight σ.val := by
      refine Finset.sum_subtype _ (fun σ => ?_) weight
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    _ = ∑ p : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4), weight (merge p) :=
      (e.sum_comp fun σ => weight σ.val).symm
    _ = (∑ π, prefixWeight π) * ∑ τ, suffixWeight τ := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro π _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro τ _
      simp only [weight, Fin.prod_univ_add (a := 4) (b := 4), prefixWeight, suffixWeight,
        mergeLeft, mergeRight]

theorem OG.S4b25c477f57c18b9961b172f871f7e35 :
    ∀ A : Fin 8 → Fin 8 → ℤ,
      let u : Fin 4 → Fin 8 := ![0,1,5,6];
      let v : Fin 4 → Fin 8 := ![2,3,4,7];
      (∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 8))).filter
        (fun σ => ∀ i : Fin 4, σ (Fin.castAdd 4 i) ∈ Set.range u),
        ∏ i : Fin 8, A i (σ i)) =
        (∑ τ : Equiv.Perm (Fin 4), ∏ i : Fin 4, A (Fin.castAdd 4 i) (u (τ i))) *
        (∑ τ : Equiv.Perm (Fin 4), ∏ i : Fin 4, A (Fin.natAdd 4 i) (v (τ i))) := by
  intro A
  let u : Fin 4 → Fin 8 := ![0, 1, 5, 6]
  let v : Fin 4 → Fin 8 := ![2, 3, 4, 7]
  let reorder : Fin 8 ≃ Fin 8 :=
    { toFun := ![0, 1, 5, 6, 2, 3, 4, 7]
      invFun := ![0, 1, 4, 5, 6, 2, 3, 7]
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by intro i; fin_cases i <;> rfl }
  let columns : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv.trans reorder
  have hu (i : Fin 4) : columns (Sum.inl i) = u i := by
    fin_cases i <;> rfl
  have hv (i : Fin 4) : columns (Sum.inr i) = v i := by
    fin_cases i <;> rfl
  exact midpointFactor A u v columns hu hv
