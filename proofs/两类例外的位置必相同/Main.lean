import Mathlib

-- Formalized with Codex assistance.
theorem OG.S937cea5e77998feb8f7c1737a489358b :
    ∀ (I X : Type) (A B C : I → X → Prop), (∀ i, ∃ x, A i x) → (∀ p : I → X, (∀ i, A i (p i)) → (∀ i, B i (p i)) ∨ (∀ i, C i (p i))) → ∀ i j x y, A i x → ¬ B i x → A j y → ¬ C j y → i = j := by
  intro I X A B C point all i j x y ax bx ay cy
  classical
  by_contra ne
  choose f hf using point
  let p := fun k => if k = i then x else if k = j then y else f k
  have ok : ∀ k, A k (p k) := by
    intro k
    dsimp only [p]
    split
    · subst k; exact ax
    · split
      · subst k; exact ay
      · exact hf k
  rcases all p ok with left | right
  · exact bx (by simpa [p] using left i)
  · exact cy (by simpa [p, Ne.symm ne] using right j)
