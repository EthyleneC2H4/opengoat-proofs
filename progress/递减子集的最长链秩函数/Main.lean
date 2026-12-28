import Mathlib

-- Formalized with Codex assistance.
theorem OG.S0bc38decc796f8d37750f30c7ac34d84 :
    ∀ (m : ℕ) (S : Finset (Fin m)) (r : Fin m → ℕ), ∀ n : ℕ, (∀ T : Finset (Fin m), (∀ i ∈ T, i ∈ S) → (∀ i ∈ T, ∀ j ∈ T, i < j → r j < r i) → T.card ≤ n) → ∃ u : Fin m → ℕ, (∀ i ∈ S, u i < n) ∧ (∀ i ∈ S, ∀ j ∈ S, i < j → r j < r i → u i < u j) := by
  intro m S r n bound
  classical
  let decreasing := fun T : Finset (Fin m) =>
    ∀ i ∈ T, ∀ j ∈ T, i < j → r j < r i
  let before := fun (i : Fin m) (T : Finset (Fin m)) =>
    ∀ a ∈ T, a < i ∧ r i < r a
  let chains := fun i => S.powerset.filter (fun T => decreasing T ∧ before i T)
  have nonempty (i : Fin m) : (chains i).Nonempty := by
    exact ⟨∅, by simp [chains, decreasing, before]⟩
  choose T member largest using fun i => Finset.exists_max_image (chains i) Finset.card (nonempty i)
  have extend (i : Fin m) (hi : i ∈ S) :
      insert i (T i) ⊆ S ∧ decreasing (insert i (T i)) ∧
        (insert i (T i)).card = (T i).card + 1 := by
    obtain ⟨sub, dec, prior⟩ := Finset.mem_filter.mp (member i)
    have fresh : i ∉ T i := fun h => lt_irrefl i (prior i h).1
    refine ⟨Finset.insert_subset_iff.mpr ⟨hi, Finset.mem_powerset.mp sub⟩, ?_,
      Finset.card_insert_of_notMem fresh⟩
    intro a ha b hb le
    rcases Finset.mem_insert.mp hb with hb' | hb'
    · subst b
      rcases Finset.mem_insert.mp ha with heq | hmem
      · exact (ne_of_lt le heq).elim
      · exact (prior a hmem).2
    · rcases Finset.mem_insert.mp ha with heq | hmem
      · subst a
        exact (not_lt_of_ge (prior b hb').1.le le).elim
      · exact dec a hmem b hb' le
  refine ⟨fun i => (T i).card, ?_, ?_⟩
  · intro i hi
    obtain ⟨sub, dec, len⟩ := extend i hi
    have le := bound _ (fun j hj => sub hj) dec
    rw [len] at le
    exact le
  · intro i hi j _ hij hr
    obtain ⟨sub, dec, len⟩ := extend i hi
    have mem : insert i (T i) ∈ chains j := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub, dec, ?_⟩
      intro a ha
      rcases Finset.mem_insert.mp ha with heq | hmem
      · subst a
        exact ⟨hij, hr⟩
      · have prev : before i (T i) := (Finset.mem_filter.mp (member i)).2.2
        exact ⟨(prev a hmem).1.trans hij, hr.trans (prev a hmem).2⟩
    have le := largest j _ mem
    rw [len] at le
    exact le

