import Mathlib
import PEqualNP.Defs.Pebble

-- Formalized with Codex assistance.
theorem OG.S987a61ecf5712301eb35dd03bd413eaf :
    open PEqualNP.Pebble in
    ∀ {n k : ℕ} (G : GateGraph n) (A : Fin k → Finset (Fin n)) (x y : Fin k → Fin n) (P : Finset (Fin n)), (∀ i, y i ∈ A i) → (∀ i, ∀ v ∈ A i, G.src v = true → v = x i) → (∀ i, ∀ v ∈ A i, G.src v = false → ∃ u ∈ A i, G.Edge u v) → (∀ i j v, v ∈ A i → v ∈ A j → i = j) → ∀ L : List (Finset (Fin n)), List.IsChain (Step G.BlackMove) (P :: L) → (∀ i, ∃ Q ∈ L, y i ∈ Q) → ∀ I : Finset (Fin k), (∀ i ∈ I, ∀ Q ∈ L, x i ∉ Q) → I.card ≤ P.card := by
  intro n k G A x y P target source pred disjoint L chain visited I absent
  classical
  have occupied (i : Fin k) (hi : i ∈ I) : ∃ v ∈ A i, v ∈ P := by
    have back (configs : List (Finset (Fin n))) (initial : Finset (Fin n))
        (valid : List.IsChain (PEqualNP.Pebble.Step G.BlackMove) (initial :: configs))
        (miss : ∀ Q ∈ configs, x i ∉ Q)
        (seen : ∃ Q ∈ configs, y i ∈ Q) : ∃ v ∈ A i, v ∈ initial := by
      induction configs generalizing initial with
      | nil => simp at seen
      | cons Q rest ih =>
        obtain ⟨move, tail⟩ := List.isChain_cons_cons.mp valid
        have touch : ∃ v ∈ A i, v ∈ Q := by
          obtain ⟨U, hU, hy⟩ := seen
          rcases List.mem_cons.mp hU with heq | hr
          · subst U
            exact ⟨y i, target i, hy⟩
          · exact ih Q tail (fun R hR => miss R (List.mem_cons_of_mem _ hR)) ⟨U, hr, hy⟩
        obtain ⟨v, hv, hvQ⟩ := touch
        obtain ⟨R, U, keep, ⟨w, hU, _, rule⟩, hQ⟩ := move
        rw [hQ, hU, Finset.mem_union, Finset.mem_singleton] at hvQ
        rcases hvQ with h | heq
        · exact ⟨v, hv, keep h⟩
        · subst w
          have nonsource : G.src v = false := by
            apply Bool.eq_false_iff.mpr
            intro src
            have hvQ' : v ∈ Q := by simp [hQ, hU]
            exact miss Q (by simp) ((source i v hv src) ▸ hvQ')
          have parents := rule.resolve_left (by simp [nonsource])
          obtain ⟨u, hu, _, hp⟩ := pred i v hv nonsource
          refine ⟨u, hu, keep ?_⟩
          rcases hp with h | h
          · exact h.symm ▸ parents.1
          · exact h.symm ▸ parents.2
    exact back L P chain (absent i hi) (visited i)
  choose v hv using (fun i : ↥I => occupied i.val i.property)
  let pick : ↥I → ↥P := fun i => ⟨v i, (hv i).2⟩
  apply Finset.card_le_card_of_injective (f := pick)
  intro i j h
  have eq : v i = v j := congrArg Subtype.val h
  exact Subtype.ext (disjoint i.val j.val (v i) (hv i).1 (eq.symm ▸ (hv j).1))

