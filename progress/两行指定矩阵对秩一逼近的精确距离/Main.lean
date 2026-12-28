import Mathlib

-- Formalized with Codex assistance.
theorem OG.S4c19fb6a0e73106a5ba7cf6244adceda :
    ∀ (F : Type) [Field F] [DecidableEq F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F) (i k : Fin n) (T : Finset (Fin n)) (s : ℕ), i ≠ k → (∀ j ∈ T, ∀ l ∈ T, j ≠ l → A i j * A k l ≠ A k j * A i l) → ((∀ (M : Matrix (Fin n) (Fin n) F), (∀ j ∈ T, M i j = A i j ∧ M k j = A k j) → ∀ u v : Fin n → F, s < (Finset.univ.filter (fun p : Fin n × Fin n => M p.1 p.2 ≠ u p.1 * v p.2)).card) ↔ s + 2 ≤ T.card) := by
  intro F _ _ n A i k T s hik indep
  constructor
  · intro tough
    have existsNZ : ∃ j ∈ T, A i j ≠ 0 ∨ A k j ≠ 0 := by
      by_contra! none
      have bad := tough 0 (fun j hj => by simp [(none j hj).1, (none j hj).2]) 0 0
      simp at bad
    obtain ⟨j, hj, h⟩ := existsNZ
    let u (p : Fin n) : F := if p = i then A i j else if p = k then A k j else 0
    let M := Matrix.of (fun p l => if l ∈ T then
      if p = i then A i l else if p = k then A k l else 0 else 0)
    have hm : ∀ l ∈ T, M i l = A i l ∧ M k l = A k l := by
      intro l hl
      simp [M, hl, Ne.symm hik]
    have pivot (r o : Fin n) (hro : r ≠ o) (ho : o = i ∨ o = k)
        (hr : r = i ∨ r = k) (nz : A r j ≠ 0) : s + 2 ≤ T.card := by
      let v (l : Fin n) : F := if l ∈ T then A r l / A r j else 0
      let E := Finset.univ.filter (fun p : Fin n × Fin n => M p.1 p.2 ≠ u p.1 * v p.2)
      have incl : E ⊆ (T.erase j).image (fun l => (o,l)) := by
        rintro ⟨p,l⟩ he
        have neq : M p l ≠ u p * v l := (Finset.mem_filter.mp he).2
        have hl : l ∈ T := by
          by_contra bad
          exact neq (by simp [M, v, bad])
        have hn : l ≠ j := by
          intro eq
          subst l
          exact neq (by simp [M, v, u, hj, div_self nz])
        have hp : p = o := by
          have hr' : u r = A r j := by rcases hr with rfl | rfl <;> simp [u, hik.symm]
          have hrM : M r l = A r l := by rcases hr with rfl | rfl <;> simp [M, hl, hik.symm]
          have hpr : p ≠ r := by
            intro eq
            subst p
            apply neq
            rw [hrM, hr']
            simp [v, hl]
            field_simp
          by_contra hpo
          have hpi : p ≠ i := by rcases hr with h1|h1 <;> rcases ho with h2|h2 <;> grind
          have hpk : p ≠ k := by rcases hr with h1|h1 <;> rcases ho with h2|h2 <;> grind
          exact neq (by simp [M, u, hpi, hpk])
        exact Finset.mem_image.mpr ⟨l, Finset.mem_erase.mpr ⟨hn,hl⟩, by rw [hp]⟩
      have upper := (Finset.card_le_card incl).trans Finset.card_image_le
      rw [Finset.card_erase_of_mem hj] at upper
      have lower : s < E.card := tough M hm u v
      omega
    rcases h with nz | nz
    · exact pivot i k hik (.inr rfl) (.inl rfl) nz
    · exact pivot k i hik.symm (.inl rfl) (.inr rfl) nz
  · intro many M hm u v
    let E := Finset.univ.filter (fun p : Fin n × Fin n => M p.1 p.2 ≠ u p.1 * v p.2)
    let B := E.image Prod.snd
    have ok (j : Fin n) (hj : j ∈ T \ B) : A i j = u i * v j ∧ A k j = u k * v j := by
      obtain ⟨ht,hb⟩ := Finset.mem_sdiff.mp hj
      have hit (r : Fin n) : M r j = u r * v j := by
        by_contra bad
        exact hb (Finset.mem_image.mpr ⟨(r,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad⟩, rfl⟩)
      exact ⟨(hm j ht).1.symm.trans (hit i), (hm j ht).2.symm.trans (hit k)⟩
    have size : (T \ B).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro j hj l hl
      by_contra hne
      apply indep j (Finset.mem_sdiff.mp hj).1 l (Finset.mem_sdiff.mp hl).1 hne
      rw [(ok j hj).1,(ok j hj).2,(ok l hl).1,(ok l hl).2]
      ring
    have bound : B.card ≤ E.card := Finset.card_image_le
    have cover : T.card ≤ (T \ B).card + B.card := by
      calc
        _ ≤ ((T \ B) ∪ B).card := Finset.card_le_card (by intro j hj; by_cases h : j ∈ B <;> simp [h,hj])
        _ ≤ _ := Finset.card_union_le _ _
    change s < E.card
    omega
