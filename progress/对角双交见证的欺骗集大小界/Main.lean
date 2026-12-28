import Mathlib

-- Formalized with Codex assistance.
theorem OG.S27efe618c4c1c9a61a0177f1dd938517 :
    ∀ (n k : ℕ) (D M : Fin k → Finset (Fin n × Fin n)), (∀ i, 1 < (D i ∩ M i).card) → (∀ i j, i ≠ j → (D i ∩ M j).card ≤ 1 ∨ (D j ∩ M i).card ≤ 1) → k ≤ n^4 := by
  intro n k D M diag off
  have atoms (i : Fin k) : ∃ a b, a ∈ D i ∩ M i ∧ b ∈ D i ∩ M i ∧ a ≠ b := by
    obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp (diag i)
    exact ⟨a, b, ha, hb, hne⟩
  choose a b h using atoms
  let pair (i : Fin k) := (a i, b i)
  have inj : Function.Injective pair := by
    intro i j eq
    by_contra hne
    have ha : a i = a j := congrArg Prod.fst eq
    have hb : b i = b j := congrArg Prod.snd eq
    have x := Finset.mem_inter.mp (h i).1
    have y := Finset.mem_inter.mp (h i).2.1
    have x' := Finset.mem_inter.mp (h j).1
    have y' := Finset.mem_inter.mp (h j).2.1
    rw [← ha] at x'
    rw [← hb] at y'
    apply (h i).2.2
    rcases off i j hne with hle | hle
    · exact Finset.card_le_one.mp hle (a i) (Finset.mem_inter.mpr ⟨x.1, x'.2⟩)
        (b i) (Finset.mem_inter.mpr ⟨y.1, y'.2⟩)
    · exact Finset.card_le_one.mp hle (a i) (Finset.mem_inter.mpr ⟨x'.1, x.2⟩)
        (b i) (Finset.mem_inter.mpr ⟨y'.1, y.2⟩)
  have bound := Fintype.card_le_of_injective pair inj
  simp only [Fintype.card_prod, Fintype.card_fin] at bound
  convert bound using 1
  ring
