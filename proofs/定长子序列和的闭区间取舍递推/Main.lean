import Mathlib

-- Formalized with Codex assistance.
theorem OG.S3ff4d28bcb15d984744b048e8015b1e5 :
    ∀ (L : List ℤ) (a t : ℤ) (k : ℕ) (d : ℤ),
      (∃ u : List ℤ, u.Sublist (a :: L) ∧ u.length = (k+1) ∧
        (t ≤ u.sum ∧ u.sum ≤ t + d)) ↔
      (∃ u : List ℤ, u.Sublist (L) ∧ u.length = (k+1) ∧
        (t ≤ u.sum ∧ u.sum ≤ t + d)) ∨
      (∃ u : List ℤ, u.Sublist (L) ∧ u.length = k ∧
        ((t-a) ≤ u.sum ∧ u.sum ≤ (t-a) + d)) := by
  intro L a t k d
  constructor
  · rintro ⟨u, hSub, hLen, hLo, hHi⟩
    rcases List.sublist_cons_iff.mp hSub with hSkip | ⟨v, rfl, hTail⟩
    · exact Or.inl ⟨u, hSkip, hLen, hLo, hHi⟩
    · simp only [List.length_cons, List.sum_cons] at hLen hLo hHi
      exact Or.inr ⟨v, hTail, by omega, by omega, by omega⟩
  · rintro (⟨u, hSub, hLen, hLo, hHi⟩ | ⟨u, hSub, hLen, hLo, hHi⟩)
    · exact ⟨u, hSub.cons a, hLen, hLo, hHi⟩
    · refine ⟨a :: u, hSub.cons_cons a, ?_, ?_, ?_⟩
      · simp only [List.length_cons, hLen]
      · simp only [List.sum_cons]
        omega
      · simp only [List.sum_cons]
        omega
