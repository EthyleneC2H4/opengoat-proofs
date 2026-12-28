import Mathlib

-- Formalized with Codex assistance.
theorem OG.S71913d9520fc49bf840d8378fa3a5adf :
    ∀ {G W : Type} [Fintype G] [DecidableEq W]
        (I : G → Finset W) (P : G → Finset W → Prop),
        ∃ e : {x : Finset W // ∀ g, P g (x ∩ I g)} ≃
          {y : Finset W × (G → Finset (Finset W)) //
            (∀ g, Odd (y.2 g).card) ∧ (∑ g, (y.2 g).card) = Fintype.card G ∧
            (∀ g, ∀ r ∈ y.2 g, P g r) ∧
            (∀ g w, w ∈ y.1 ∩ I g ↔ Odd ((y.2 g).filter (fun r => w ∈ r)).card)},
        ∀ x, (e x).val.1 = x.val := by
  intro G W _ _ I P
  classical
  let X := {x : Finset W // ∀ g, P g (x ∩ I g)}
  let Y := {y : Finset W × (G → Finset (Finset W)) //
        (∀ g, Odd (y.2 g).card) ∧ (∑ g, (y.2 g).card) = Fintype.card G ∧
        (∀ g, ∀ r ∈ y.2 g, P g r) ∧
        (∀ g w, w ∈ y.1 ∩ I g ↔ Odd ((y.2 g).filter (fun r => w ∈ r)).card)}
  have one (y : Y) (g : G) : (y.val.2 g).card = 1 := by
    have lower (i : G) (_ : i ∈ (Finset.univ : Finset G)) :
        1 ≤ (y.val.2 i).card := by
      obtain ⟨n, hn⟩ := y.property.1 i
      omega
    have total : (∑ _i : G, (1 : ℕ)) = ∑ i : G, (y.val.2 i).card := by
      rw [y.property.2.1]
      simp
    exact ((Finset.sum_eq_sum_iff_of_le lower).mp total g (Finset.mem_univ g)).symm
  have singleton (y : Y) (g : G) : y.val.2 g = {y.val.1 ∩ I g} := by
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (one y g)
    have h : y.val.1 ∩ I g = r := by
      ext w
      rw [y.property.2.2.2 g w, hr]
      rw [Finset.filter_singleton]
      by_cases hw : w ∈ r <;> simp [hw]
    rw [h, hr]
  let encode : X → Y := fun x =>
    ⟨(x.val, fun g => {x.val ∩ I g}), by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro g
        simp
      · simp
      · intro g r hr
        obtain rfl := Finset.mem_singleton.mp hr
        exact x.property g
      · intro g w
        by_cases hw : w ∈ x.val ∩ I g
        · simp only [Finset.filter_singleton, hw, ite_true, Finset.card_singleton]
          simp
        · simp only [Finset.filter_singleton, hw, ite_false, Finset.card_empty]
          simp⟩
  let decode : Y → X := fun y =>
    ⟨y.val.1, fun g => y.property.2.2.1 g _ (by rw [singleton]; simp)⟩
  have right : Function.RightInverse decode encode := by
    intro y
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext g
      exact (singleton y g).symm
  exact ⟨⟨encode, decode, fun _ => rfl, right⟩, fun _ => rfl⟩

