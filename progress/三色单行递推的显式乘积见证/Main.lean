import Mathlib

-- Formalized with Codex assistance.
theorem OG.S0f0dd6676b1f5e7f72011ba2e1507e75 :
    let m := 1; let I := Fin 3 × Fin m; let side := fun (F : Finset I → Fin 3 → ℚ) => ∃ (o : I ≃ Fin (3*m)) (a : I → ℚ) (h : I → I → ℚ) (b : I → Fin 3 → ℚ) (u : Finset I → I → ℚ), (∀ S i, u S i = if i ∈ S then a i + ∑ j ∈ Finset.univ.filter (fun j => o j < o i), u S j * h j i else 0) ∧ (∀ S c, F S c = 1 + ∑ i, u S i * b i c); ∃ F G : Finset I → Fin 3 → ℚ, side F ∧ side G ∧ ∀ S c, S.card ≤ 1 → F S c * G S c = if (∀ i ∈ S, i.1 = c) then (1/2 : ℚ)^S.card else 0 := by
  dsimp only
  let I := Fin 3 × Fin 1
  let order : I ≃ Fin (3*1) := finProdFinEquiv
  let score (j : I) (c : Fin 3) : ℚ := if j.1 = c then -(1/2) else -1
  let F (S : Finset I) (c : Fin 3) : ℚ :=
    1 + ∑ j : I, (if j ∈ S then (1 : ℚ) else 0) * score j c
  refine ⟨F, fun _ _ => 1, ?_, ?_, ?_⟩
  · refine ⟨order, fun _ => 1, fun _ _ => 0, score,
      fun S j => if j ∈ S then 1 else 0, ?_, ?_⟩
    · intro S j
      simp
    · intro S c
      rfl
  · refine ⟨order, fun _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, ?_, ?_⟩
    · intro S j
      simp
    · intro S c
      simp
  · intro S c hs
    have hc : S.card = 0 ∨ S.card = 1 := by omega
    rcases hc with h | h
    · rw [Finset.card_eq_zero.mp h]
      simp [F]
    · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h
      have value : F {j} c = 1 + score j c := by simp [F, ite_mul]
      rw [value]
      by_cases same : j.1 = c <;> norm_num [score, same]

