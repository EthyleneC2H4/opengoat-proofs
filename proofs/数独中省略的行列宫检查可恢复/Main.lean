import Mathlib

-- Formalized with Codex assistance.
namespace GridRecovery

-- Count each value once in every source group. Its target-group index
-- is then a permutation as soon as every other target group is complete.
theorem transfer {n : ℕ} (g : Fin n → Fin n → Fin n → Fin (n*n))
    (key : Fin n)
    (rows : ∀ i, Function.Injective (fun p : Fin n × Fin n => g i p.1 p.2))
    (cols : ∀ j, j ≠ key → Function.Injective (fun p : Fin n × Fin n => g p.1 j p.2)) :
    Function.Injective (fun p : Fin n × Fin n => g p.1 key p.2) := by
  classical
  have onto (F : Fin n × Fin n → Fin (n*n)) (hF : Function.Injective F) :
      Function.Surjective F := by
    exact ((Fintype.bijective_iff_injective_and_card F).2 ⟨hF,by simp⟩).2
  rintro ⟨a,b⟩ ⟨c,d⟩ eq
  change g a key b = g c key d at eq
  let y := g a key b
  have locate (i : Fin n) : ∃ p : Fin n × Fin n, g i p.1 p.2 = y :=
    onto _ (rows i) y
  choose pos hp using locate
  have unique (i j k : Fin n) (h : g i j k = y) : pos i = (j,k) :=
    rows i ((hp i).trans h.symm)
  have ha := unique a key b rfl
  have hc := unique c key d eq.symm
  have surj : Function.Surjective (fun i => (pos i).1) := by
    intro j
    by_cases hj : j = key
    · exact ⟨a,by simp [ha,hj]⟩
    obtain ⟨⟨i,k⟩,he⟩ := onto _ (cols j hj) y
    exact ⟨i,congrArg Prod.fst (unique i j k he)⟩
  have ac := (Finite.injective_iff_surjective.mpr surj) (show (pos a).1 = (pos c).1 from by rw [ha,hc])
  subst c
  rw [ha] at hc
  have hbd : b = d := congrArg (fun x : Fin n × Fin n => x.2) hc
  rw [hbd]

end GridRecovery

theorem OG.S1cc7dbe8dae4f104a61c35949a7f8cb5 :
    ∀ (n : ℕ) (g : Fin n → Fin n → Fin n → Fin n → Fin (n * n)) (R C D : Fin n → Fin n → Prop), let A := fun i a ↦ Function.Injective (fun p : Fin n × Fin n ↦ g i a p.1 p.2); let L := fun j b ↦ Function.Injective (fun p : Fin n × Fin n ↦ g p.1 p.2 j b); let B := fun j i ↦ Function.Injective (fun p : Fin n × Fin n ↦ g i p.1 j p.2); let U := fun H : Fin n → Fin n → Prop ↦ ∀ i a b, H i a → H i b → a = b; U R → U C → U D → (∀ j b i, C j b → ¬ D j i) → (∀ i a, ¬ R i a → A i a) → (∀ j b, ¬ C j b → L j b) → (∀ j i, ¬ D j i → B j i) → (∀ i a, A i a) ∧ (∀ j b, L j b) ∧ (∀ j i, B j i) := by
  intro n g R C D A L B U hr hc hd separate rows cols boxes
  have fullCols : ∀ j b, L j b := by
    intro j b
    by_cases h : C j b
    · apply GridRecovery.transfer (fun i k a => g i a j k) b
      · intro i
        exact (boxes j i (separate j b i h)).comp (Equiv.prodComm _ _).injective
      · exact fun k ne => cols j k (fun hk => ne (hc j k b hk h))
    exact cols j b h
  have fullBoxes : ∀ j i, B j i := by
    intro j i
    by_cases h : D j i
    · have aux := GridRecovery.transfer (fun b k a => g k a j b) i (fullCols j)
        (fun k ne => (boxes j k (fun hk => ne (hd j k i hk h))).comp (Equiv.prodComm _ _).injective)
      exact aux.comp (Equiv.prodComm _ _).injective
    exact boxes j i h
  refine ⟨?_,fullCols,fullBoxes⟩
  intro i a
  by_cases h : R i a
  · exact GridRecovery.transfer (fun j c b => g i c j b) a (fun j => fullBoxes j i)
      (fun c ne => rows i c (fun hc => ne (hr i c a hc h)))
  exact rows i a h
