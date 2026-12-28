import Mathlib
/- R7 local combinatorial lemma, developed with Codex assistance. -/
namespace DirectedExtraction

private theorem smallIncoming {n d : ℕ} (U : Fin n → Finset (Fin n))
    (bound : ∀ i, (U i).card ≤ d) (S : Finset (Fin n)) (nonempty : S.Nonempty) :
    ∃ i ∈ S, (S.filter fun j => i ∈ U j).card ≤ d := by
  have total : (∑ i ∈ S, (S.filter fun j => i ∈ U j).card) ≤ ∑ _i ∈ S, d := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum ?_
    intro j _
    rw [← Finset.card_filter]
    exact (Finset.card_le_card (show S.filter (fun i => i ∈ U j) ⊆ U j from
      fun _ h => (Finset.mem_filter.mp h).2)).trans (bound j)
  by_contra! bad
  exact (not_lt_of_ge total) (Finset.sum_lt_sum_of_nonempty nonempty bad)

/-- A directed graph of outdegree at most d has an independent r-set
inside every S with at least r * (2*d+1) vertices. Loops are ignored. -/
theorem independentSet {n d : ℕ} (U : Fin n → Finset (Fin n))
    (bound : ∀ i, (U i).card ≤ d) (r : ℕ) (S : Finset (Fin n))
    (room : r * (2*d+1) ≤ S.card) :
    ∃ T : Finset (Fin n), T ⊆ S ∧ T.card = r ∧
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j → j ∉ U i := by
  induction r generalizing S with
  | zero => exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | succ r ih =>
    rw [Nat.succ_mul] at room
    have nonempty : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i, hi, incoming⟩ := smallIncoming U bound S nonempty
    let B := insert i (U i ∪ S.filter (fun j => i ∈ U j))
    have limit : B.card ≤ 2*d+1 := by
      have h₁ := Finset.card_insert_le i (U i ∪ S.filter (fun j => i ∈ U j))
      have h₂ := Finset.card_union_le (U i) (S.filter (fun j => i ∈ U j))
      have h₃ := bound i
      unfold B
      omega
    have rest : r * (2*d+1) ≤ (S \ B).card := by
      have h₁ := Finset.card_sdiff_add_card_inter S B
      have h₂ := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := B))
      omega
    obtain ⟨T, sub, size, free⟩ := ih (S \ B) rest
    have safe (j : Fin n) (hj : j ∈ T) : j ∈ S ∧ j ≠ i ∧ j ∉ U i ∧ i ∉ U j := by
      obtain ⟨inS, away⟩ := Finset.mem_sdiff.mp (sub hj)
      simp only [B, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, inS, true_and,
        not_or] at away
      exact ⟨inS, away⟩
    have fresh : i ∉ T := fun h => (safe i h).2.1 rfl
    refine ⟨insert i T, Finset.insert_subset_iff.mpr ⟨hi, fun j hj => (safe j hj).1⟩,
      by rw [Finset.card_insert_of_notMem fresh, size], ?_⟩
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with hai | haT
    · subst a
      rcases Finset.mem_insert.mp hb with hbi | hbT
      · exact (hab hbi.symm).elim
      · exact (safe b hbT).2.2.1
    · rcases Finset.mem_insert.mp hb with hbi | hbT
      · subst b
        exact (safe a haT).2.2.2
      · exact free a haT b hbT hab

/-- Enumerate the extracted vertices without identifying any two indices. -/
theorem independentMap {n d r : ℕ} (U : Fin n → Finset (Fin n))
    (bound : ∀ i, (U i).card ≤ d) (room : r * (2*d+1) ≤ n) :
    ∃ e : Fin r → Fin n, Function.Injective e ∧
      ∀ i j, i ≠ j → e j ∉ U (e i) := by
  obtain ⟨T, _, size, free⟩ := independentSet U bound r Finset.univ (by simpa using room)
  let index : Fin r ≃ ↥T :=
    (Fintype.equivFinOfCardEq (show Fintype.card ↥T = r by simpa using size)).symm
  let e : Fin r → Fin n := fun i => (index i).val
  have inj : Function.Injective e := fun _ _ h => index.injective (Subtype.ext h)
  exact ⟨e, inj, fun i j h => free (e i) (index i).property (e j) (index j).property
    (fun he => h (inj he))⟩

end DirectedExtraction

