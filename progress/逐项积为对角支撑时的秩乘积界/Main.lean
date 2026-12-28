import Mathlib

-- Formalized with Codex assistance.
theorem OG.S3a930f2e62c15ac52c01b8e7262c33e1 :
    let C := Fin 3
    let V := C → ℚ
    let T := C → C → ℚ
    let rel := fun (P : T) (a : V) => ∀ j : C, (∑ i : C, a i * P i j) = 0
    let allLive := fun a : V => ∀ i : C, a i ≠ 0
    let diagSupport := fun (P Q : T) => ∀ i j : C, P i j * Q i j ≠ 0 ↔ i = j
    ∀ (P Q : T) (a b : V), diagSupport P Q →
    let r := fun A : T => Module.finrank ℚ (Submodule.span ℚ (Set.range fun j : C => fun i : C => A i j))
    3 ≤ r P * r Q := by
  intro C V T rel allLive diagSupport P Q a b diag r
  let U := Submodule.span ℚ (Set.range fun j : C => fun i : C => P i j)
  let W := Submodule.span ℚ (Set.range fun j : C => fun i : C => Q i j)
  let p (j : C) : U := ⟨fun i => P i j, Submodule.subset_span ⟨j, rfl⟩⟩
  let q (j : C) : W := ⟨fun i => Q i j, Submodule.subset_span ⟨j, rfl⟩⟩
  -- Coordinatewise multiplication of the two column spaces.
  let B : U →ₗ[ℚ] W →ₗ[ℚ] V :=
    (LinearMap.mul ℚ V).compl₁₂ U.subtype W.subtype
  let F : TensorProduct ℚ U W →ₗ[ℚ] V := TensorProduct.lift B
  have onto : Function.Surjective F := by
    intro x
    refine ⟨∑ j : C, (x j / (P j j * Q j j)) • TensorProduct.tmul ℚ (p j) (q j), ?_⟩
    funext i
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [map_smul, Pi.smul_apply]
      change x i / (P i i * Q i i) * (P i i * Q i i) = x i
      exact div_mul_cancel₀ _ ((diag i i).mpr rfl)
    · intro j _ hji
      rw [map_smul, Pi.smul_apply]
      have hz : P i j * Q i j = 0 := not_ne_iff.mp (mt (diag i j).mp (Ne.symm hji))
      change x j / (P j j * Q j j) * (P i j * Q i j) = 0
      rw [hz, mul_zero]
  have le := LinearMap.finrank_le_finrank_of_surjective onto
  rw [Module.finrank_tensorProduct] at le
  have dim : Module.finrank ℚ V = 3 := by simp [V, C]
  rw [dim] at le
  exact le
