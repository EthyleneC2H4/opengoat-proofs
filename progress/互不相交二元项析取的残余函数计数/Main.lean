import Mathlib

-- Formalized with Codex assistance.
theorem OG.S4ec301a7d4517d6bcdfc7d68ef43b7db :
    ∀ m d : ℕ, 0 < d →
      let X := ℕ → Prop
      let F := X → Prop
      let f : F := fun x => (∃ j < m, x j ∧ x (m+d+j)) ∨ (∃ j, m ≤ j ∧ j < m+d ∧ x j)
      let cover := fun (P : X) (R : Finset F) => ∀ x : X,
        (fun y : X => f (fun j => @ite Prop (P j) (Classical.propDecidable _) (x j) (y j))) ∈ R
      (∀ P, ∃ R, cover P R ∧ R.card ≤ 2^m+1) ∧
        ∀ R, cover (fun i => i < m+d) R → 2^m+1 ≤ R.card := by
  classical
  intro m d hd X F f cover
  have card : Fintype.card (Fin m → Bool) = 2^m := by simp
  constructor
  · intro P
    -- A single bit per pair records whether all fixed endpoints are true.
    let desc : (Fin m → Bool) → F := fun a y =>
      (∃ j : Fin m, a j = true ∧ (¬ P j → y j) ∧ (¬ P (m+d+j) → y (m+d+j))) ∨
      ∃ j, m ≤ j ∧ j < m+d ∧ ¬ P j ∧ y j
    refine ⟨insert (fun _ => True) (Finset.univ.image desc),?_,?_⟩
    · intro x
      by_cases hit : ∃ j, m ≤ j ∧ j < m+d ∧ P j ∧ x j
      · obtain ⟨j,hj,hj',p,xj⟩ := hit
        apply Finset.mem_insert.mpr
        left
        funext y
        apply propext
        refine ⟨fun _ => trivial,fun _ => Or.inr ⟨j,hj,hj',?_⟩⟩
        simpa only [ite_eq_left p] using xj
      · let a : Fin m → Bool := fun j => decide ((P j → x j) ∧ (P (m+d+j) → x (m+d+j)))
        apply Finset.mem_insert_of_mem
        refine Finset.mem_image.mpr ⟨a,Finset.mem_univ _,?_⟩
        funext y
        have sel (j : ℕ) : (if P j then x j else y j) ↔
            (P j → x j) ∧ (¬ P j → y j) := by
          by_cases h : P j <;> simp [h]
        apply propext
        simp only [desc, f, a, decide_eq_true_iff,sel]
        constructor
        · rintro (⟨j,⟨u,v⟩,w,z⟩ | ⟨j,h1,h2,h3,h4⟩)
          · exact .inl ⟨j,j.isLt,⟨u,w⟩,v,z⟩
          · exact .inr ⟨j,h1,h2,fun h => (h3 h).elim,fun _ => h4⟩
        · rintro (⟨j,hj,⟨u,w⟩,v,z⟩ | ⟨j,h1,h2,u,v⟩)
          · exact .inl ⟨⟨j,hj⟩,⟨u,v⟩,w,z⟩
          · have hn : ¬P j := fun h => hit ⟨j,h1,h2,h,u h⟩
            exact .inr ⟨j,h1,h2,hn,v hn⟩
    · have h := Finset.card_image_le (f := desc) (s := Finset.univ)
      rw [Finset.card_univ, card] at h
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right h _)
  · intro R hr
    let g : (Fin m → Bool) → F := fun a y => ∃ j : Fin m, a j = true ∧ y (m+d+j)
    have hinj : Function.Injective g := by
      have test (a : Fin m → Bool) (i : Fin m) :
          g a (fun j => j = m+d+i) ↔ a i = true := by
        constructor
        · rintro ⟨j,hj,he⟩
          have eq : j = i := Fin.ext (Nat.add_left_cancel he)
          exact eq ▸ hj
        · intro h
          exact ⟨i,h,rfl⟩
      intro a b h
      funext i
      apply Bool.eq_iff_iff.mpr
      rw [← test a i, ← test b i, h]
    have ht : (fun _ : X => True) ∈ R := by
      have h := hr (fun _ => True)
      convert h using 1
      funext y
      apply propext
      refine ⟨fun _ => .inr ⟨m,le_rfl,by omega,?_⟩, fun _ => trivial⟩
      simp [show m < m+d by omega]
    have hg (a : Fin m → Bool) : g a ∈ R := by
      let x : X := fun j => if hj : j < m then a ⟨j,hj⟩ = true else False
      have h := hr x
      convert h using 1
      funext y
      apply propext
      constructor
      · rintro ⟨j,hj,hj'⟩
        refine .inl ⟨j,j.isLt,?_,?_⟩
        · simpa [x,show j.val < m+d by omega,j.isLt] using hj
        · simpa using hj'
      · rintro (⟨j,hj,h1,h2⟩|⟨j,hj,hj',hx⟩)
        · refine ⟨⟨j,hj⟩,?_,?_⟩
          · simpa [x,show j < m+d by omega,hj] using h1
          · simpa using h2
        · simp [x,hj',Nat.not_lt.mpr hj] at hx
    have dis : (fun _ : X => True) ∉ Finset.univ.image g := by
      intro h
      obtain ⟨a,_,ha⟩ := Finset.mem_image.mp h
      have u := congrFun ha (fun _ => False)
      simp [g] at u
    have incl : insert (fun _ : X => True) (Finset.univ.image g) ⊆ R := by
      intro r h
      rcases Finset.mem_insert.mp h with hh|hh
      · exact hh.symm ▸ ht
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hh
      exact hg a
    have b := Finset.card_le_card incl
    rw [Finset.card_insert_of_notMem dis,Finset.card_image_of_injective _ hinj,
      Finset.card_univ,card] at b
    exact b
