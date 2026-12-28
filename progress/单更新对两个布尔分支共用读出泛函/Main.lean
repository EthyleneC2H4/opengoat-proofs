import Mathlib

-- Formalized with Codex assistance.
theorem OG.S6fef7815f309f4b8bf9d97f5b7f46c66 :
    let C := Fin 3
    let L := Option C × Bool
    let V := fun n : ℕ => Fin n → ℚ
    let fits := fun (n : ℕ) (A : L → Module.End ℚ (V n)) (r p : C → ℕ) =>
      ∃ (u : V n) (v : V n →ₗ[ℚ] ℚ),
        (∀ x, A (none,true) x = A (none,false) x + v x • u) ∧
        ∀ c : C, ∃ (b : Fin 2 → V n) (a : Fin 2 → V n →ₗ[ℚ] ℚ) (h : Fin 2 → ℚ),
          ∀ x, A (some c,false) x = A (none,false) x +
            (∑ i : Fin 2, if i.val < r c then a i x • b i else 0) ∧
          A (some c,true) x = A (some c,false) x +
            (v x + ∑ i : Fin 2, if i.val < p c then h i * a i x else 0) •
            (u + ∑ i : Fin 2, if p c ≤ i.val ∧ i.val < r c then h i • b i else 0)
    ∀ (m : ℕ) (A : L → Module.End ℚ (V m)) (r p : C → ℕ), fits m A r p →
    ∀ c : C, r c = 1 → p c = 1 → ∃ v : V m →ₗ[ℚ] ℚ, ∀ d : Bool, ∃ b : V m, ∀ x, A (some c,d) x - A (none,d) x = v x • b := by
  intro C L V fits m A r p fit c hr hp
  obtain ⟨u,v,base,cols⟩ := fit
  obtain ⟨b,a,h,rows⟩ := cols c
  refine ⟨a 0, ?_⟩
  intro d
  cases d with
  | false =>
    refine ⟨b 0, fun x => ?_⟩
    rw [(rows x).1]
    simp [hr]
  | true =>
    refine ⟨b 0 + h 0 • u, fun x => ?_⟩
    rw [(rows x).2, (rows x).1, base]
    simp [Fin.sum_univ_two, hr, hp, add_smul, mul_smul, smul_add]
    module
