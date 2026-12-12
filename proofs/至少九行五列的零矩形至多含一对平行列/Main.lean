import Mathlib

/-!
Proof of OpenGoat task 60f6eb02284b. The incidence lemmas and the bound
for rectangles with at least nine rows and five columns come from the
local review of 8b2699b69d7f. Formalized with Codex assistance.
-/

namespace R6Review

def masks : List ℕ :=
  [34636833, 35719234, 37884036, 42213640, 50872848,
   69345793, 71581730, 76022852, 83921032, 68227344,
   138938625, 142643714, 151068708, 135413832, 136578192,
   276906113, 285345026, 269748740, 271061032, 272670800,
   553914433, 538452098, 539017476, 541132296, 545392688]

private def hit (j : Fin 30) : Finset (Fin 25) :=
  Finset.univ.filter (fun i => (masks.getD i.val 0).testBit j.val = true)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem hit_card : ∀ j : Fin 30, (hit j).card = 5 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem hit_inter : ∀ i j : Fin 30, i ≠ j → (hit i ∩ hit j).card ≤ 1 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem parallel_disjoint :
    ∀ i j : Fin 30, i ≠ j → i.val / 5 = j.val / 5 → Disjoint (hit i) (hit j) := by decide

private theorem pair_direction (u v : Fin 30) (h : u.val / 5 = v.val / 5) :
    ∀ i ∈ ({u,v} : Finset (Fin 30)), i.val / 5 = u.val / 5 := by
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · rfl
  · exact h.symm

private theorem parallel_union_card (J : Finset (Fin 30)) (d : ℕ)
    (h : ∀ i ∈ J, i.val / 5 = d) : (J.biUnion hit).card = J.card * 5 := by
  have disj : (↑J : Set (Fin 30)).PairwiseDisjoint hit := by
    intro i hi j hj hne
    exact parallel_disjoint i j hne ((h i hi).trans (h j hj).symm)
  rw [Finset.card_biUnion disj]
  simp [hit_card]

private theorem overlap_bound (P Q : Finset (Fin 30)) (disj : Disjoint P Q) :
    ((P.biUnion hit) ∩ (Q.biUnion hit)).card ≤ P.card * Q.card := by
  let pairs := P ×ˢ Q
  let overlap (p : Fin 30 × Fin 30) := hit p.1 ∩ hit p.2
  have incl : (P.biUnion hit) ∩ (Q.biUnion hit) ⊆ pairs.biUnion overlap := by
    intro v hv
    obtain ⟨hP,hQ⟩ := Finset.mem_inter.mp hv
    obtain ⟨i,hi,hvi⟩ := Finset.mem_biUnion.mp hP
    obtain ⟨j,hj,hvj⟩ := Finset.mem_biUnion.mp hQ
    exact Finset.mem_biUnion.mpr ⟨(i,j), Finset.mem_product.mpr ⟨hi,hj⟩,
      Finset.mem_inter.mpr ⟨hvi,hvj⟩⟩
  calc
    _ ≤ (pairs.biUnion overlap).card := Finset.card_le_card incl
    _ ≤ ∑ p ∈ pairs, (overlap p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ pairs, (1 : ℕ) := by
      refine Finset.sum_le_sum ?_
      intro ij hij
      obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
      have ne : ij.1 ≠ ij.2 := by
        intro h
        exact (Finset.disjoint_left.mp disj) hi (h.symm ▸ hj)
      exact hit_inter _ _ ne
    _ = _ := by simp [pairs]

def zeroAt (i : Fin 25) (j : Fin 30) : Prop :=
  (masks.getD i.val 0).testBit j.val = false

/-- Maximality is unnecessary. Five columns suffice to force the upper bound. -/
theorem atMostOneParallelPair (rows : Finset (Fin 25)) (cols : Finset (Fin 30))
    (sizeRows : 9 ≤ rows.card) (sizeCols : 5 ≤ cols.card)
    (allZero : ∀ i ∈ rows, ∀ j ∈ cols, zeroAt i j)
    (a b c d : Fin 30) (ha : a ∈ cols) (hb : b ∈ cols) (hc : c ∈ cols) (hd : d ∈ cols)
    (hab : a ≠ b) (hcd : c ≠ d) (dirAB : a.val / 5 = b.val / 5)
    (dirCD : c.val / 5 = d.val / 5) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  classical
  have cap (J : Finset (Fin 30)) (sub : J ⊆ cols) : (J.biUnion hit).card ≤ 16 := by
    have disj : Disjoint rows (J.biUnion hit) := by
      refine Finset.disjoint_left.mpr ?_
      intro i hi h
      obtain ⟨j,hj,hitj⟩ := Finset.mem_biUnion.mp h
      have hZero : (masks.getD i.val 0).testBit j.val = false := allZero i hi j (sub hj)
      have hHit : (masks.getD i.val 0).testBit j.val = true := (Finset.mem_filter.mp hitj).2
      rw [hZero] at hHit
      contradiction
    have h := Finset.card_le_univ (rows ∪ J.biUnion hit)
    rw [Finset.card_union_of_disjoint disj, Fintype.card_fin] at h
    omega
  have addLine (J : Finset (Fin 30)) (sub : J ⊆ cols) (small : J.card < 5) :
      (J.biUnion hit).card + 5 ≤ 16 + J.card := by
    have enough : J.card < cols.card := lt_of_lt_of_le small sizeCols
    obtain ⟨l, hl, fresh⟩ := Finset.exists_mem_notMem_of_card_lt_card enough
    have hInter : (hit l ∩ J.biUnion hit).card ≤ J.card := by
      simpa using overlap_bound ({l} : Finset (Fin 30)) J
        (Finset.disjoint_singleton_left.mpr fresh)
    have hSum := Finset.card_union_add_card_inter (hit l) (J.biUnion hit)
    rw [hit_card] at hSum
    have full := cap (insert l J) (Finset.insert_subset_iff.mpr ⟨hl,sub⟩)
    rw [Finset.biUnion_insert] at full
    omega
  by_contra different
  let P : Finset (Fin 30) := {a,b}
  let Q : Finset (Fin 30) := {c,d}
  let J := P ∪ Q
  have cardP : P.card = 2 := by simp [P,hab]
  have cardQ : Q.card = 2 := by simp [Q,hcd]
  have pCols : P ⊆ cols := by
    intro i hi
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> assumption
  have qCols : Q ⊆ cols := by
    intro i hi
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> assumption
  have jCols : J ⊆ cols := Finset.union_subset pCols qCols
  have unequal : P ≠ Q := by
    intro same
    have aQ : a ∈ Q := same ▸ (show a ∈ P by simp [P])
    have bQ : b ∈ Q := same ▸ (show b ∈ P by simp [P])
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at aQ bQ
    rcases aQ with h₁ | h₁ <;> rcases bQ with h₂ | h₂
    · exact hab (h₁.trans h₂.symm)
    · exact different (Or.inl ⟨h₁,h₂⟩)
    · exact different (Or.inr ⟨h₁,h₂⟩)
    · exact hab (h₁.trans h₂.symm)
  by_cases separate : Disjoint P Q
  · have cardJ : J.card = 4 := by
      change (P ∪ Q).card = 4
      rw [Finset.card_union_of_disjoint separate, cardP, cardQ]
    have hitsP : (P.biUnion hit).card = 10 := by
      rw [parallel_union_card P (a.val/5) (pair_direction a b dirAB), cardP]
    have hitsQ : (Q.biUnion hit).card = 10 := by
      rw [parallel_union_card Q (c.val/5) (pair_direction c d dirCD), cardQ]
    have im : J.biUnion hit = P.biUnion hit ∪ Q.biUnion hit := by
      simp only [J, Finset.union_biUnion]
    have overl := overlap_bound P Q separate
    rw [cardP,cardQ] at overl
    have hUnion := Finset.card_union_add_card_inter (P.biUnion hit) (Q.biUnion hit)
    rw [← im,hitsP,hitsQ] at hUnion
    have upper := addLine J jCols (by omega)
    omega
  · have hInter : (P ∩ Q).Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro empty
      exact separate (Finset.disjoint_iff_inter_eq_empty.mpr empty)
    obtain ⟨z,hz⟩ := hInter
    have hzP := (Finset.mem_inter.mp hz).1
    have hzQ := (Finset.mem_inter.mp hz).2
    have common : ∀ i ∈ J, i.val / 5 = a.val / 5 := by
      intro i hi
      rcases Finset.mem_union.mp hi with h | h
      · exact pair_direction a b dirAB i h
      · exact (pair_direction c d dirCD i h).trans
          ((pair_direction c d dirCD z hzQ).symm.trans (pair_direction a b dirAB z hzP))
    have hIpos : 0 < (P ∩ Q).card := Finset.card_pos.mpr ⟨z,hz⟩
    have hUnion := Finset.card_union_add_card_inter P Q
    change J.card + (P ∩ Q).card = P.card + Q.card at hUnion
    rw [cardP,cardQ] at hUnion
    have atLeast : 3 ≤ J.card := by
      by_contra h
      have leP : J.card ≤ P.card := by omega
      have leQ : J.card ≤ Q.card := by omega
      exact unequal ((Finset.eq_of_subset_of_card_le (Finset.subset_union_left : P ⊆ J) leP).trans
        (Finset.eq_of_subset_of_card_le (Finset.subset_union_right : Q ⊆ J) leQ).symm)
    have cardJ : J.card = 3 := by omega
    have hHits : (J.biUnion hit).card = 15 := by
      rw [parallel_union_card J (a.val/5) common, cardJ]
    have upper := addLine J jCols (by omega)
    omega

end R6Review

theorem OG.Sf88fd1cb75d3cf1e2954d5709bad39f2 :
    let M : List ℕ := [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
    let R := Finset (Fin 25) × Finset (Fin 30)
    let zero := fun (i : Fin 25) (j : Fin 30) => (M.getD i.val 0).testBit j.val = false
    let area := fun r : R => r.1.card * r.2.card
    let block := fun r : R => (∀ i ∈ r.1, ∀ j ∈ r.2, zero i j) ∧ r.1.Nonempty ∧ r.2.Nonempty ∧ (∀ i, (∀ j ∈ r.2, zero i j) → i ∈ r.1) ∧ (∀ j, (∀ i ∈ r.1, zero i j) → j ∈ r.2)
    ∀ C : R, 9 ≤ C.1.card → 5 ≤ C.2.card → (∀ i ∈ C.1, ∀ j ∈ C.2, zero i j) → ∀ a ∈ C.2, ∀ b ∈ C.2, ∀ c ∈ C.2, ∀ d ∈ C.2, a ≠ b → c ≠ d → a.val / 5 = b.val / 5 → c.val / 5 = d.val / 5 → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  dsimp only
  intro C rows cols allZero a ha b hb c hc d hd hab hcd dirAB dirCD
  exact R6Review.atMostOneParallelPair C.1 C.2 rows cols allZero
    a b c d ha hb hc hd hab hcd dirAB dirCD
