import Mathlib

/-!
Local refutation for marks 0, 1, 4 in the zero-rectangle model from
the published sibling OpenGoat task bcc1da7ca12e. The certificate covers
every admissible block with gain at least 54, using the incidence bound
and a pruned enumeration. Formalized with Codex assistance.
-/

/-!
# A sharp height bound for zero rectangles with six columns

The abstract argument uses the first two incidence moments and the odd
intersection count along a parallel class. Only the final specialization
and its attaining example use the explicit masks.

Grid source: https://opengoat.com/c/pnp/t/60f6eb02284b5d9d1a384bb578091b4bbdab085b0085b82063321e60f9c894ce.json
Related existence question: https://opengoat.com/c/pnp/t/d5d002cec490a0fbdb5e790341f229b275d35a805aa77269b8ae97ca240b8399.json
Formalized with Codex assistance.
-/

open Finset

namespace SixLineBound

variable {P L : Type} [DecidableEq P]
variable (line : L → Finset P) (dir : L → ℕ) (S : Finset L)

/-- Number of selected lines through the point. -/
def degree (x : P) : ℤ := ∑ i ∈ S, if x ∈ line i then (1 : ℤ) else 0

/-- A covered point of multiplicity two contributes no defect. -/
def defect (m : ℤ) : ℤ := if m = 0 then 0 else (m - 2)^2

private lemma defect_nonneg (m : ℤ) : 0 ≤ defect m := by
  unfold defect
  split
  · exact le_rfl
  · exact sq_nonneg _

/-- Count flags, weighting each incident point by f. -/
private lemma sum_incidence [Fintype P] (f : P → ℤ) :
    (∑ x, degree line S x * f x) = ∑ i ∈ S, ∑ x ∈ line i, f x := by
  simp only [degree, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_filter]
  simp

private lemma mass_on_line [DecidableEq L]
    (meet : ∀ i j, ((line i ∩ line j).card : ℤ) =
      (if i = j then 5 else 0) + 1 - (if dir i = dir j then 1 else 0))
    (six : S.card = 6) (i : L) :
    (∑ x ∈ line i, degree line S x) =
      (if i ∈ S then 5 else 0) + 6 - ((S.filter fun j => dir i = dir j).card : ℤ) := by
  unfold degree
  rw [Finset.sum_comm]
  have aux (j : L) : ((line i).filter fun x => x ∈ line j) = line i ∩ line j := by
    ext x
    simp
  simp only [Finset.sum_boole, aux, meet, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_const, six]
  simp

omit [DecidableEq P] in
/-- A line with odd total multiplicity contains a point of positive defect. -/
private lemma defect_of_five (T : Finset P) (m : P → ℤ) (h : (∑ x ∈ T, m x) = 5) :
    1 ≤ ∑ x ∈ T, defect (m x) := by
  by_contra! small
  have hn : ∀ x ∈ T, 0 ≤ defect (m x) := fun _ _ => defect_nonneg _
  have hz : ∑ x ∈ T, defect (m x) = 0 := by
    have := Finset.sum_nonneg hn
    omega
  have pointwise := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hz
  have even : (∑ x ∈ T, m x) = 2 * (∑ x ∈ T, if m x = 0 then 0 else (1 : ℤ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro x hx
    have eq := pointwise x hx
    by_cases hm : m x = 0
    · simp [hm]
    · rw [defect, ite_eq_right hm] at eq
      rw [ite_eq_right hm]
      nlinarith
  omega

variable [Fintype P] [Fintype L] [DecidableEq L]

/-- The four other lines parallel to a selected line of mass ten have mass five.
They are disjoint, so their defects accumulate outside the selected line. -/
private lemma four_away
    (meet : ∀ i j, ((line i ∩ line j).card : ℤ) =
      (if i = j then 5 else 0) + 1 - (if dir i = dir j then 1 else 0))
    (bundle : ∀ i, (univ.filter fun j => dir i = dir j).card = 5)
    (six : S.card = 6) (i : L) (hi : i ∈ S)
    (hm : (∑ x ∈ line i, degree line S x) = 10) :
    (∑ x ∈ line i, defect (degree line S x)) + 4 ≤ ∑ x, defect (degree line S x) := by
  let B := univ.filter fun j => dir i = dir j
  have hB : i ∈ B := by simp [B]
  have hsize : (B.erase i).card = 4 := by rw [card_erase_of_mem hB, show B.card = 5 from bundle i]
  have hc : (S.filter fun j => dir i = dir j).card = 1 := by
    rw [mass_on_line line dir S meet six i, ite_eq_left hi] at hm
    omega
  have hsame (j : L) (hj : j ∈ B) : dir i = dir j := (mem_filter.mp hj).2
  have disjoint : (↑B : Set L).PairwiseDisjoint line := by
    intro j hj k hk ne
    have h := meet j k
    rw [ite_eq_right ne, ite_eq_left ((hsame j hj).symm.trans (hsame k hk))] at h
    apply Finset.disjoint_iff_inter_eq_empty.mpr
    apply Finset.card_eq_zero.mp
    omega
  have lower (j : L) (hj : j ∈ B.erase i) :
      (1 : ℤ) ≤ ∑ x ∈ line j, defect (degree line S x) := by
    obtain ⟨ne, hb⟩ := mem_erase.mp hj
    have he := hsame j hb
    have out : j ∉ S := by
      intro h
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
      have h1 : i ∈ S.filter (fun x => dir i = dir x) := mem_filter.mpr ⟨hi, rfl⟩
      have h2 : j ∈ S.filter (fun x => dir i = dir x) := mem_filter.mpr ⟨h, he⟩
      rw [ha, mem_singleton] at h1 h2
      exact ne (h2.trans h1.symm)
    apply defect_of_five
    rw [mass_on_line line dir S meet six j, ite_eq_right out, ← he, hc]
    norm_num
  have h4 := Finset.sum_le_sum lower
  rw [sum_const, hsize] at h4
  have hsub : (∑ x ∈ B.biUnion line, defect (degree line S x)) ≤
      ∑ x, defect (degree line S x) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => defect_nonneg _)
  rw [sum_biUnion disjoint, ← add_sum_erase B _ hB] at hsub
  norm_num at h4
  exact (add_le_add_right h4 _).trans hsub

omit [Fintype P] [Fintype L] [DecidableEq L] in
private lemma outside_zero (x : P) (h : x ∉ S.biUnion line) :
    degree line S x = 0 := by
  unfold degree
  exact Finset.sum_eq_zero (fun i hi => ite_eq_right (fun hx => h (mem_biUnion.mpr ⟨i,hi,hx⟩)))

/-- Any six lines cover at least seventeen points under the order-five incidence
axioms. Neither field coordinates nor maximality of a zero rectangle is needed. -/
theorem seventeen
    (five : ∀ i, (line i).card = 5)
    (meet : ∀ i j, ((line i ∩ line j).card : ℤ) =
      (if i = j then 5 else 0) + 1 - (if dir i = dir j then 1 else 0))
    (bundle : ∀ i, (univ.filter fun j => dir i = dir j).card = 5)
    (six : S.card = 6) : 17 ≤ (S.biUnion line).card := by
  by_contra! small
  let m := degree line S
  let W := ∑ x, defect (m x)
  let mass := fun i => ∑ x ∈ line i, m x
  have nonneg : 0 ≤ W := sum_nonneg (fun _ _ => defect_nonneg _)
  have first : (∑ x, m x) = 30 := by
    simpa [m, five, six] using sum_incidence line S (fun _ => 1)
  have second : (∑ x, m x * m x) = ∑ i ∈ S, mass i := sum_incidence line S m
  have point (x : P) :
      defect (m x) ≤ m x * m x - 4 * m x + (if x ∈ S.biUnion line then 4 else 0) := by
    by_cases hx : x ∈ S.biUnion line
    · rw [ite_eq_left hx, defect]
      split
      · next e =>
        rw [e]
        norm_num
      · exact le_of_eq (by ring)
    · have e : m x = 0 := outside_zero line S x hx
      simp [hx, e, defect]
  have count : (∑ x : P, if x ∈ S.biUnion line then (4 : ℤ) else 0) =
      ((S.biUnion line).card : ℤ) * 4 := by
    rw [← sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  -- With at most sixteen hit points, the total defect is at most four.
  have budget : W + 56 ≤ ∑ i ∈ S, mass i := by
    have h := Finset.sum_le_sum (s := univ) (fun x _ => point x)
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, first, second, count] at h
    unfold W
    omega
  have bound (i : L) (hi : i ∈ S) : mass i ≤ 10 := by
    have pos : 0 < (S.filter fun j => dir i = dir j).card :=
      card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, rfl⟩⟩
    unfold mass m
    rw [mass_on_line line dir S meet six i, ite_eq_left hi]
    omega
  have cap : (∑ i ∈ S, mass i) ≤ 60 := by
    simpa [six] using (sum_le_sum (s := S) (g := fun _ => (10 : ℤ)) bound)
  -- Six masses below ten would sum to at most 54, contradicting the budget.
  have exists_ten : ∃ i ∈ S, mass i = 10 := by
    by_contra! allSmall
    have h9 (i : L) (hi : i ∈ S) : mass i ≤ 9 := by
      have hi₁ := bound i hi
      have hi₂ := allSmall i hi
      omega
    have low : (∑ i ∈ S, mass i) ≤ 54 := by
      simpa [six] using (sum_le_sum (s := S) (g := fun _ => (9 : ℤ)) h9)
    omega
  obtain ⟨i, hi, hmi⟩ := exists_ten
  have away (j : L) (hj : j ∈ S) (hm : mass j = 10) :
      (∑ x ∈ line j, defect (m x)) + 4 ≤ W :=
    four_away line dir S meet bundle six j hj hm
  have four : W = 4 := by
    have := away i hi hmi
    have pos : 0 ≤ ∑ x ∈ line i, defect (m x) := sum_nonneg (fun _ _ => defect_nonneg _)
    omega
  -- Equality forces every selected line to have mass ten.
  have tight : ∀ j ∈ S, mass j = 10 := by
    apply (sum_eq_sum_iff_of_le (s := S) (g := fun _ => (10 : ℤ)) bound).mp
    simp only [sum_const, six, nsmul_eq_mul]
    omega
  -- All four units of defect lie off each selected line, leaving none at all.
  have zero : W = 0 := by
    unfold W
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : x ∈ S.biUnion line
    · obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hx
      have h₁ := away j hj (tight j hj)
      have h₂ : defect (m x) ≤ ∑ y ∈ line j, defect (m y) :=
        single_le_sum (fun _ _ => defect_nonneg _) hxj
      have := defect_nonneg (m x)
      omega
    · have h : m x = 0 := outside_zero line S x hx
      simp [h, defect]
  omega

end SixLineBound

namespace AG25

-- The columns are the 30 lines. A one bit means the row lies on that line.
def masks : List ℕ :=
  [34636833, 35719234, 37884036, 42213640, 50872848,
   69345793, 71581730, 76022852, 83921032, 68227344,
   138938625, 142643714, 151068708, 135413832, 136578192,
   276906113, 285345026, 269748740, 271061032, 272670800,
   553914433, 538452098, 539017476, 541132296, 545392688]

def line (j : Fin 30) : Finset (Fin 25) :=
  univ.filter fun i => (masks.getD i.val 0).testBit j.val = true

def dir (j : Fin 30) : ℕ := j.val / 5

def zeroAt (i : Fin 25) (j : Fin 30) : Prop :=
  (masks.getD i.val 0).testBit j.val = false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem five : ∀ i, (line i).card = 5 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem meet : ∀ i j, ((line i ∩ line j).card : ℤ) =
    (if i = j then 5 else 0) + 1 - (if dir i = dir j then 1 else 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem bundle : ∀ i, (univ.filter fun j => dir i = dir j).card = 5 := by decide

/-- Six or more columns of zeros leave room for at most eight rows. -/
theorem atMostEight (rows : Finset (Fin 25)) (cols : Finset (Fin 30))
    (hc : 6 ≤ cols.card) (hz : ∀ i ∈ rows, ∀ j ∈ cols, zeroAt i j) :
    rows.card ≤ 8 := by
  obtain ⟨S, hsub, hs⟩ := Finset.exists_subset_card_eq hc
  have low := SixLineBound.seventeen line dir S five meet bundle hs
  have disj : Disjoint rows (S.biUnion line) := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi h
    obtain ⟨j, hj, hHit⟩ := mem_biUnion.mp h
    have e := (mem_filter.mp hHit).2
    have hzero := hz i hi j (hsub hj)
    unfold zeroAt at hzero
    rw [hzero] at e
    contradiction
  have cap := card_le_univ (rows ∪ S.biUnion line)
  rw [card_union_of_disjoint disj, Fintype.card_fin] at cap
  omega

-- A maximal rectangle attaining the bound. All indices are zero-based.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sharpExample :
    let rows : Finset (Fin 25) := {2, 4, 8, 9, 14, 17, 22, 23}
    let cols : Finset (Fin 30) := {0, 1, 5, 6, 13, 23}
    let z := fun (i : Fin 25) (j : Fin 30) => (masks.getD i.val 0).testBit j.val = false
    rows.card = 8 ∧ cols.card = 6 ∧ (∀ i ∈ rows, ∀ j ∈ cols, z i j) ∧
      (∀ i, (∀ j ∈ cols, z i j) → i ∈ rows) ∧
      (∀ j, (∀ i ∈ rows, z i j) → j ∈ cols) := by decide

/-- The largest height of a zero rectangle with exactly six columns is eight. -/
theorem exactHeight :
    IsGreatest {h : ℕ | ∃ rows : Finset (Fin 25), ∃ cols : Finset (Fin 30),
      rows.card = h ∧ cols.card = 6 ∧ ∀ i ∈ rows, ∀ j ∈ cols, zeroAt i j} 8 := by
  constructor
  · exact ⟨{2, 4, 8, 9, 14, 17, 22, 23}, {0, 1, 5, 6, 13, 23},
      sharpExample.1, sharpExample.2.1, sharpExample.2.2.1⟩
  · rintro h ⟨rows, cols, rfl, hc, hz⟩
    exact atMostEight rows cols hc.ge hz

end AG25


namespace R8Three

open Finset
open scoped BigOperators

abbrev Block := Finset (Fin 25) × Finset (Fin 30)

def opening : Block := ({0,1,5,6,13,23}, {2,4,7,8,12,19,23,24,28})

def gain (B : Block) : ℕ :=
  B.1.card * B.2.card - (B.1 ∩ opening.1).card * (B.2 ∩ opening.2).card

def zeroCols (i : Fin 25) : Finset (Fin 30) :=
  univ.filter (fun j => (AG25.masks.getD i.val 0).testBit j.val = false)

private theorem mem_zeroCols (i : Fin 25) (j : Fin 30) :
    j ∈ zeroCols i ↔ AG25.zeroAt i j := by
  simp [zeroCols, AG25.zeroAt]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lineFive : ∀ j, (AG25.line j).card = 5 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem linePair : ∀ i j, i ≠ j → (AG25.line i ∩ AG25.line j).card ≤ 1 := by decide

private theorem meetUnion (J : Finset (Fin 30)) (i : Fin 30) (h : i ∉ J) :
    (AG25.line i ∩ J.biUnion AG25.line).card ≤ J.card := by
  have included :
      AG25.line i ∩ J.biUnion AG25.line ⊆ J.biUnion (fun j => AG25.line i ∩ AG25.line j) := by
    intro r hr
    obtain ⟨h1,h2⟩ := mem_inter.mp hr
    obtain ⟨j,hj,h3⟩ := mem_biUnion.mp h2
    exact mem_biUnion.mpr ⟨j,hj,mem_inter.mpr ⟨h1,h3⟩⟩
  calc
    _ ≤ (J.biUnion (fun j => AG25.line i ∩ AG25.line j)).card := card_le_card included
    _ ≤ ∑ j ∈ J, (AG25.line i ∩ AG25.line j).card := card_biUnion_le
    _ ≤ ∑ _j ∈ J, (1 : ℕ) := by
      exact sum_le_sum fun j hj => linePair i j (fun e => h (e.symm ▸ hj))
    _ = _ := by simp

private theorem smallCover (J : Finset (Fin 30)) :
    10 * J.card ≤ 2 * (J.biUnion AG25.line).card + J.card * (J.card - 1) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert i J hAway ih =>
      rw [card_insert_of_notMem hAway, biUnion_insert]
      have hm := meetUnion J i hAway
      have hb := card_union_add_card_inter (AG25.line i) (J.biUnion AG25.line)
      rw [lineFive] at hb
      have algebra : (J.card + 1) * J.card = J.card * (J.card - 1) + 2 * J.card := by
        cases h : J.card with
        | zero => simp
        | succ n => simp only [Nat.succ_sub_one]; ring
      rw [Nat.add_sub_cancel, algebra]
      omega

private theorem rowBudget (B : Block)
    (hz : ∀ i ∈ B.1, ∀ j ∈ B.2, AG25.zeroAt i j) :
    B.1.card + (B.2.biUnion AG25.line).card ≤ 25 := by
  have ds : Disjoint B.1 (B.2.biUnion AG25.line) := by
    refine disjoint_left.mpr ?_
    intro r hr hit
    obtain ⟨j,hj,hit⟩ := mem_biUnion.mp hit
    have htrue := (mem_filter.mp hit).2
    have hzero := hz r hr j hj
    unfold AG25.zeroAt at hzero
    rw [hzero] at htrue
    contradiction
  have cap := card_le_univ (B.1 ∪ B.2.biUnion AG25.line)
  simpa only [card_union_of_disjoint ds, Fintype.card_fin] using cap

private theorem widthAtLeastSeven (B : Block)
    (hz : ∀ i ∈ B.1, ∀ j ∈ B.2, AG25.zeroAt i j) (h : 54 ≤ gain B) :
    7 ≤ B.2.card := by
  have area : 54 ≤ B.1.card * B.2.card := h.trans (Nat.sub_le _ _)
  by_contra small
  by_cases six : B.2.card = 6
  · have rb := AG25.atMostEight B.1 B.2 (by omega) hz
    rw [six] at area
    omega
  have tiny : B.2.card ≤ 5 := by omega
  have cover := smallCover B.2
  have room := rowBudget B hz
  interval_cases hwidth : B.2.card <;> norm_num at cover area <;> omega

def scan (rows : Finset (Fin 25)) (cols : Finset (Fin 30)) :
    List (Fin 25) → List Block
  | [] => if 54 ≤ gain (rows,cols) then [(rows,cols)] else []
  | i :: rest =>
      if 7 ≤ cols.card ∧ rows.card ≤ 8 then
        scan rows cols rest ++ scan (insert i rows) (cols ∩ zeroCols i) rest
      else []

private theorem scan_complete (rest : List (Fin 25)) (B : Block) (rows : Finset (Fin 25))
    (cols : Finset (Fin 30)) (sub : rows ⊆ B.1)
    (remaining : ∀ i ∈ B.1, i ∈ rows ∨ i ∈ rest)
    (invariant : ∀ j, j ∈ cols ↔ ∀ i ∈ rows, AG25.zeroAt i j)
    (hwidth : 7 ≤ B.2.card) (hheight : B.1.card ≤ 8)
    (hz : ∀ i ∈ B.1, ∀ j ∈ B.2, AG25.zeroAt i j)
    (maxCols : ∀ j, (∀ i ∈ B.1, AG25.zeroAt i j) → j ∈ B.2)
    (hgain : 54 ≤ gain B) : B ∈ scan rows cols rest := by
  classical
  induction rest generalizing rows cols with
  | nil =>
      have eq : rows = B.1 := by
        refine subset_antisymm sub ?_
        intro i hi
        exact (remaining i hi).resolve_right (by simp)
      subst rows
      have cq : cols = B.2 := by
        ext j
        exact (invariant j).trans ⟨maxCols j, fun hj i hi => hz i hi j hj⟩
      subst cols
      simp [scan,hgain]
  | cons i rest ih =>
      have subs : B.2 ⊆ cols := fun j hj =>
        (invariant j).mpr fun r hr => hz r (sub hr) j hj
      have hguard : 7 ≤ cols.card ∧ rows.card ≤ 8 :=
        ⟨hwidth.trans (card_le_card subs), (card_le_card sub).trans hheight⟩
      simp only [scan, ite_eq_left hguard, List.mem_append]
      by_cases hi : i ∈ B.1
      · right
        apply ih (insert i rows) (cols ∩ zeroCols i) (insert_subset_iff.mpr ⟨hi,sub⟩) _ _
        · intro j hj
          rcases remaining j hj with hr | hr
          · exact Or.inl (mem_insert_of_mem hr)
          · rcases List.mem_cons.mp hr with rfl | h
            · exact Or.inl (mem_insert_self _ _)
            · exact Or.inr h
        · intro j
          simp only [mem_inter, invariant, mem_zeroCols, forall_mem_insert, and_comm]
      · left
        apply ih rows cols sub _ invariant
        intro j hj
        rcases remaining j hj with hr | hr
        · exact Or.inl hr
        · rcases List.mem_cons.mp hr with rfl | h
          · exact (hi hj).elim
          · exact Or.inr h

def remainingRows (p : Fin 25 × Fin 30) : List (Fin 25) :=
  (List.finRange 25).filter
    (fun i => i ≠ p.1 ∧ i ≠ 0 ∧ p.2 ∈ zeroCols i)

def candidateBlocks (p : Fin 25 × Fin 30) : List Block :=
  scan {p.1} (zeroCols p.1) (remainingRows p)

theorem complete (p : Fin 25 × Fin 30) (B : Block)
    (hz : ∀ i ∈ B.1, ∀ j ∈ B.2, AG25.zeroAt i j)
    (maxCols : ∀ j, (∀ i ∈ B.1, AG25.zeroAt i j) → j ∈ B.2)
    (notZero : 0 ∉ B.1) (hp1 : p.1 ∈ B.1) (hp2 : p.2 ∈ B.2)
    (hgain : 54 ≤ gain B) : B ∈ candidateBlocks p := by
  have hwidth := widthAtLeastSeven B hz hgain
  have hheight := AG25.atMostEight B.1 B.2 (by omega) hz
  refine scan_complete _ _ _ _ (singleton_subset_iff.mpr hp1) ?_ ?_ hwidth hheight hz maxCols hgain
  · intro i hi
    by_cases same : i = p.1
    · exact Or.inl (mem_singleton.mpr same)
    · right
      have nz : i ≠ 0 := fun e => notZero (e ▸ hi)
      have hcol := (mem_zeroCols i p.2).mpr (hz i hi p.2 hp2)
      simp [remainingRows, same, nz, hcol]
  · intro j
    rw [mem_zeroCols]
    constructor
    · intro h i hi
      exact (mem_singleton.mp hi).symm ▸ h
    · intro h
      exact h p.1 (mem_singleton_self _)

end R8Three

namespace R8Three

open Finset

def bitCols (w : ℕ) : Finset (Fin 30) := univ.filter (fun j => w.testBit j.val = true)

def zeroWord (i : Fin 25) : ℕ := (2^30 - 1) ^^^ AG25.masks.getD i.val 0

private theorem bitZero (i : Fin 25) : bitCols (zeroWord i) = zeroCols i := by
  ext j
  have low : ((2:ℕ)^30-1).testBit j.val = true := by
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true j.isLt
  simp only [bitCols, zeroCols, mem_filter, mem_univ, true_and, zeroWord, Nat.testBit_xor, low]
  cases (AG25.masks.getD i.val 0).testBit j.val <;> decide

private theorem bitInter (u v : ℕ) : bitCols (u &&& v) = bitCols u ∩ bitCols v := by
  ext j
  simp [bitCols, Nat.testBit_and]

def bitCount (w : ℕ) : ℕ := (List.finRange 30).countP (fun j => w.testBit j.val)

private theorem bitCountEq (w : ℕ) : bitCount w = (bitCols w).card := by
  let xs := (List.finRange 30).filter (fun j => w.testBit j.val)
  have hn : xs.Nodup := (List.nodup_finRange 30).filter _
  have he : xs.toFinset = bitCols w := by
    ext j
    simp [xs, bitCols]
  rw [bitCount, List.countP_eq_length_filter]
  change xs.length = _
  exact (List.toFinset_card_of_nodup hn).symm.trans (congrArg Finset.card he)

def aWord : ℕ := 294130068

private theorem bitOpening : bitCols aWord = opening.2 := by decide

def gainWord (rs : Finset (Fin 25)) (w : ℕ) : ℕ :=
  rs.card * bitCount w - (rs ∩ opening.1).card * bitCount (w &&& aWord)

private theorem gainWordEq (rs : Finset (Fin 25)) (w : ℕ) :
    gainWord rs w = gain (rs,bitCols w) := by
  simp only [gainWord, gain, bitCountEq, bitInter, bitOpening]

def scanBits (rows : Finset (Fin 25)) (w : ℕ) : List (Fin 25) → List Block
  | [] => if 54 ≤ gainWord rows w then [(rows,bitCols w)] else []
  | i :: is =>
      if 7 ≤ bitCount w ∧ rows.card ≤ 8 then
        scanBits rows w is ++ scanBits (insert i rows) (w &&& zeroWord i) is
      else []

private theorem scanBits_eq (todo : List (Fin 25)) (rows : Finset (Fin 25)) (w : ℕ) :
    scanBits rows w todo = scan rows (bitCols w) todo := by
  induction todo generalizing rows w with
  | nil => simp only [scanBits, scan, gainWordEq]
  | cons i is ih => simp only [scanBits, scan, ih, bitCountEq, bitInter, bitZero]

def candidateBits (p : Fin 25 × Fin 30) : List Block :=
  scanBits {p.1} (zeroWord p.1) (remainingRows p)

theorem candidateBits_eq (p : Fin 25 × Fin 30) : candidateBits p = candidateBlocks p := by
  simp only [candidateBits, candidateBlocks, scanBits_eq, bitZero]

private def inTable (table result : List Block) : Bool :=
  result.all (fun B => decide (B ∈ table))

private theorem joinGood {table : List Block} {rows : Finset (Fin 25)} {w : ℕ}
    {i : Fin 25} {rest : List (Fin 25)}
    (leftOK : inTable table (scanBits rows w rest) = true)
    (rightOK : inTable table (scanBits (insert i rows) (w &&& zeroWord i) rest) = true) :
    inTable table (scanBits rows w (i::rest)) = true := by
  by_cases h : 7 ≤ bitCount w ∧ rows.card ≤ 8
  · simp only [scanBits, ite_eq_left h, inTable, List.all_append]
    change inTable table (scanBits rows w rest) &&
      inTable table (scanBits (insert i rows) (w &&& zeroWord i) rest) = true
    simp [leftOK, rightOK]
  · simp [scanBits, h, inTable]


private def known0 : List Block := [({2,4,10,12,15,24},{1,3,6,10,15,18,20,21,26}),({2,10,15,18,22,24},{1,6,9,10,13,18,20,24,26}),({2,4,8,18,22,24},{0,1,6,10,13,16,18,20,27}),({2,7,8,18,19,24},{0,1,8,9,14,16,18,20,27}),({2,7,9,16,19,21},{0,3,5,9,11,14,18,21,27}),({2,4,16,19,21,22},{0,3,5,11,16,18,23,26,27}),({2,9,10,12,21,24},{3,6,9,10,14,15,18,21,28}),({2,4,10,11,22,24},{3,6,10,13,16,18,20,26,28}),({2,4,11,12,21,24},{0,3,6,8,10,18,21,26,28}),({2,4,7,11,16,19},{0,3,5,11,16,18,20,21,29}),({2,7,8,10,11,16},{4,5,13,14,16,18,20,21,29}),({2,4,11,12,15,19},{3,8,10,11,18,20,21,26,29}),({2,4,10,11,15,16},{3,5,6,13,18,20,21,26,29}),({2,4,7,9,15,16},{3,5,11,13,15,18,21,27,29})]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers0_0 : inTable known0 (scanBits {2} 1035857787 [9,10,11,12,13,15,16,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers0_1 : inTable known0 (scanBits {8,2} 951936883 [9,10,11,12,13,15,16,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers0_2 : inTable known0 (scanBits {7,2} 959834939 [9,10,11,12,13,15,16,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers0_3 : inTable known0 (scanBits {8,7,2} 943022899 [9,10,11,12,13,15,16,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers0_4 : inTable known0 (scanBits {5,2} 966643066 [9,10,11,12,13,15,16,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers0_5 : inTable known0 (scanBits {8,5,2} 949831026 [9,10,11,12,13,15,16,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers0_6 : inTable known0 (scanBits {7,5,2} 957729082 [9,10,11,12,13,15,16,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers0_7 : inTable known0 (scanBits {8,7,5,2} 940917042 [9,10,11,12,13,15,16,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers0_8 : inTable known0 (scanBits {4,2} 1018539371 [9,10,11,12,13,15,16,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers0_9 : inTable known0 (scanBits {8,4,2} 951395683 [9,10,11,12,13,15,16,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers0_10 : inTable known0 (scanBits {7,4,2} 943040811 [9,10,11,12,13,15,16,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers0_11 : inTable known0 (scanBits {8,7,4,2} 943005987 [9,10,11,12,13,15,16,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers0_12 : inTable known0 (scanBits {5,4,2} 949325162 [9,10,11,12,13,15,16,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers0_13 : inTable known0 (scanBits {8,5,4,2} 949290338 [9,10,11,12,13,15,16,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers0_14 : inTable known0 (scanBits {7,5,4,2} 940935466 [9,10,11,12,13,15,16,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers0_15 : inTable known0 (scanBits {8,7,5,4,2} 940900642 [9,10,11,12,13,15,16,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers0_16 : inTable known0 (scanBits {1,2} 1033692985 [9,10,11,12,13,15,16,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers0_17 : inTable known0 (scanBits {8,1,2} 949774129 [9,10,11,12,13,15,16,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers0_18 : inTable known0 (scanBits {7,1,2} 957670201 [9,10,11,12,13,15,16,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers0_19 : inTable known0 (scanBits {8,7,1,2} 940860209 [9,10,11,12,13,15,16,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers0_20 : inTable known0 (scanBits {5,1,2} 966575416 [9,10,11,12,13,15,16,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers0_21 : inTable known0 (scanBits {8,5,1,2} 949765424 [9,10,11,12,13,15,16,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers0_22 : inTable known0 (scanBits {7,5,1,2} 957661496 [9,10,11,12,13,15,16,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers0_23 : inTable known0 (scanBits {8,7,5,1,2} 940851504 [9,10,11,12,13,15,16,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers0_24 : inTable known0 (scanBits {4,1,2} 1016374569 [9,10,11,12,13,15,16,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers0_25 : inTable known0 (scanBits {8,4,1,2} 949232929 [9,10,11,12,13,15,16,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers0_26 : inTable known0 (scanBits {7,4,1,2} 940876073 [9,10,11,12,13,15,16,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers0_27 : inTable known0 (scanBits {8,7,4,1,2} 940843297 [9,10,11,12,13,15,16,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers0_28 : inTable known0 (scanBits {5,4,1,2} 949257512 [9,10,11,12,13,15,16,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers0_29 : inTable known0 (scanBits {8,5,4,1,2} 949224736 [9,10,11,12,13,15,16,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers0_30 : inTable known0 (scanBits {7,5,4,1,2} 940867880 [9,10,11,12,13,15,16,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers0_31 : inTable known0 (scanBits {8,7,5,4,1,2} 940835104 [9,10,11,12,13,15,16,18,19,21,22,23,24]) = true := by decide

private theorem verified0 : inTable known0 (candidateBits (2,18)) = true := by
  change inTable known0 (scanBits { 2 } 1035857787 [1,4,5,7,8,9,10,11,12,13,15,16,18,19,21,22,23,24]) = true
  exact (joinGood (joinGood (joinGood (joinGood (joinGood covers0_0 covers0_1) (joinGood covers0_2 covers0_3)) (joinGood (joinGood covers0_4 covers0_5) (joinGood covers0_6 covers0_7))) (joinGood (joinGood (joinGood covers0_8 covers0_9) (joinGood covers0_10 covers0_11)) (joinGood (joinGood covers0_12 covers0_13) (joinGood covers0_14 covers0_15)))) (joinGood (joinGood (joinGood (joinGood covers0_16 covers0_17) (joinGood covers0_18 covers0_19)) (joinGood (joinGood covers0_20 covers0_21) (joinGood covers0_22 covers0_23))) (joinGood (joinGood (joinGood covers0_24 covers0_25) (joinGood covers0_26 covers0_27)) (joinGood (joinGood covers0_28 covers0_29) (joinGood covers0_30 covers0_31)))))

private def known1 : List Block := [({7,10,11,16,17,20},{3,4,5,7,13,14,16,21,25}),({9,11,12,16,17,24},{0,3,6,7,14,19,21,22,25}),({3,4,10,11,19,20},{2,5,7,10,16,17,20,21,26}),({3,4,11,12,18,22},{0,6,7,10,11,17,20,22,26}),({4,11,16,18,22,24},{0,6,7,13,16,18,20,22,26}),({11,12,17,19,20,24},{3,7,8,10,14,19,21,25,26}),({10,11,16,19,20,24},{2,3,7,14,16,20,21,25,26}),({7,9,11,12,16,19},{0,3,7,11,14,18,21,25,29}),({7,9,10,11,17,19},{3,5,7,14,17,21,24,25,29})]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers1_0 : inTable known1 (scanBits {11} 931098109 [7,9,10,12,13,16,17,18,19,20,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers1_1 : inTable known1 (scanBits {6,11} 859516381 [7,9,10,12,13,16,17,18,19,20,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers1_2 : inTable known1 (scanBits {5,11} 861752828 [7,9,10,12,13,16,17,18,19,20,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers1_3 : inTable known1 (scanBits {6,5,11} 857279964 [7,9,10,12,13,16,17,18,19,20,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers1_4 : inTable known1 (scanBits {4,11} 880225773 [7,9,10,12,13,16,17,18,19,20,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers1_5 : inTable known1 (scanBits {6,4,11} 808660429 [7,9,10,12,13,16,17,18,19,20,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers1_6 : inTable known1 (scanBits {5,4,11} 810880492 [7,9,10,12,13,16,17,18,19,20,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers1_7 : inTable known1 (scanBits {6,5,4,11} 806424012 [7,9,10,12,13,16,17,18,19,20,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers1_8 : inTable known1 (scanBits {3,11} 897273077 [7,9,10,12,13,16,17,18,19,20,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers1_9 : inTable known1 (scanBits {6,3,11} 825953493 [7,9,10,12,13,16,17,18,19,20,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers1_10 : inTable known1 (scanBits {5,3,11} 827935988 [7,9,10,12,13,16,17,18,19,20,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers1_11 : inTable known1 (scanBits {6,5,3,11} 823725268 [7,9,10,12,13,16,17,18,19,20,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers1_12 : inTable known1 (scanBits {4,3,11} 879955173 [7,9,10,12,13,16,17,18,19,20,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers1_13 : inTable known1 (scanBits {6,4,3,11} 808651973 [7,9,10,12,13,16,17,18,19,20,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers1_14 : inTable known1 (scanBits {5,4,3,11} 810618084 [7,9,10,12,13,16,17,18,19,20,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers1_15 : inTable known1 (scanBits {6,5,4,3,11} 806423748 [7,9,10,12,13,16,17,18,19,20,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers1_16 : inTable known1 (scanBits {1,11} 895378877 [7,9,10,12,13,16,17,18,19,20,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers1_17 : inTable known1 (scanBits {6,1,11} 823797149 [7,9,10,12,13,16,17,18,19,20,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers1_18 : inTable known1 (scanBits {5,1,11} 828130748 [7,9,10,12,13,16,17,18,19,20,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers1_19 : inTable known1 (scanBits {6,5,1,11} 823657884 [7,9,10,12,13,16,17,18,19,20,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers1_20 : inTable known1 (scanBits {4,1,11} 878060973 [7,9,10,12,13,16,17,18,19,20,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers1_21 : inTable known1 (scanBits {6,4,1,11} 806495629 [7,9,10,12,13,16,17,18,19,20,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers1_22 : inTable known1 (scanBits {5,4,1,11} 810812844 [7,9,10,12,13,16,17,18,19,20,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers1_23 : inTable known1 (scanBits {6,5,4,1,11} 806356364 [7,9,10,12,13,16,17,18,19,20,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers1_24 : inTable known1 (scanBits {3,1,11} 895108277 [7,9,10,12,13,16,17,18,19,20,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers1_25 : inTable known1 (scanBits {6,3,1,11} 823788693 [7,9,10,12,13,16,17,18,19,20,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers1_26 : inTable known1 (scanBits {5,3,1,11} 827868340 [7,9,10,12,13,16,17,18,19,20,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers1_27 : inTable known1 (scanBits {6,5,3,1,11} 823657620 [7,9,10,12,13,16,17,18,19,20,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers1_28 : inTable known1 (scanBits {4,3,1,11} 877790373 [7,9,10,12,13,16,17,18,19,20,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers1_29 : inTable known1 (scanBits {6,4,3,1,11} 806487173 [7,9,10,12,13,16,17,18,19,20,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers1_30 : inTable known1 (scanBits {5,4,3,1,11} 810550436 [7,9,10,12,13,16,17,18,19,20,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers1_31 : inTable known1 (scanBits {6,5,4,3,1,11} 806356100 [7,9,10,12,13,16,17,18,19,20,22,23,24]) = true := by decide

private theorem verified1 : inTable known1 (candidateBits (11,7)) = true := by
  change inTable known1 (scanBits { 11 } 931098109 [1,3,4,5,6,7,9,10,12,13,16,17,18,19,20,22,23,24]) = true
  exact (joinGood (joinGood (joinGood (joinGood (joinGood covers1_0 covers1_1) (joinGood covers1_2 covers1_3)) (joinGood (joinGood covers1_4 covers1_5) (joinGood covers1_6 covers1_7))) (joinGood (joinGood (joinGood covers1_8 covers1_9) (joinGood covers1_10 covers1_11)) (joinGood (joinGood covers1_12 covers1_13) (joinGood covers1_14 covers1_15)))) (joinGood (joinGood (joinGood (joinGood covers1_16 covers1_17) (joinGood covers1_18 covers1_19)) (joinGood (joinGood covers1_20 covers1_21) (joinGood covers1_22 covers1_23))) (joinGood (joinGood (joinGood covers1_24 covers1_25) (joinGood covers1_26 covers1_27)) (joinGood (joinGood covers1_28 covers1_29) (joinGood covers1_30 covers1_31)))))

private def known4 : List Block := [({3,4,8,17,21,22},{0,5,6,10,12,16,17,22,27}),({3,7,8,16,17,21},{0,4,5,12,14,16,21,22,27}),({4,7,9,15,17,20},{1,3,5,13,15,17,21,22,27}),({4,8,9,17,18,22},{0,1,6,10,13,17,22,23,27}),({8,9,15,17,20,22},{1,5,10,13,17,19,22,25,27}),({7,9,16,17,20,24},{3,7,13,14,15,21,22,25,27}),({2,4,15,17,20,24},{1,3,8,10,13,15,21,26,27}),({3,4,17,18,22,24},{0,1,6,7,10,16,22,26,27}),({3,4,16,17,21,24},{0,6,12,15,16,21,22,26,27}),({2,4,17,19,20,21},{3,5,8,10,16,21,23,26,27}),({2,3,17,18,21,24},{0,6,10,14,15,16,24,26,27}),({3,4,7,8,17,19},{0,1,5,12,16,17,21,27,29}),({2,3,8,9,17,19},{0,1,5,10,14,19,21,27,29}),({3,4,8,9,15,17},{1,5,6,10,17,21,22,27,29})]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers4_0 : inTable known4 (scanBits {17} 803993083 [6,7,8,9,15,16,18,19,20,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers4_1 : inTable known4 (scanBits {5,17} 734647802 [6,7,8,9,15,16,18,19,20,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers4_2 : inTable known4 (scanBits {4,17} 753120747 [6,7,8,9,15,16,18,19,20,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers4_3 : inTable known4 (scanBits {5,4,17} 683775466 [6,7,8,9,15,16,18,19,20,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers4_4 : inTable known4 (scanBits {3,17} 762041587 [6,7,8,9,15,16,18,19,20,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers4_5 : inTable known4 (scanBits {5,3,17} 692704498 [6,7,8,9,15,16,18,19,20,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers4_6 : inTable known4 (scanBits {4,3,17} 744723683 [6,7,8,9,15,16,18,19,20,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers4_7 : inTable known4 (scanBits {5,4,3,17} 675386594 [6,7,8,9,15,16,18,19,20,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers4_8 : inTable known4 (scanBits {2,17} 766109051 [6,7,8,9,15,16,18,19,20,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers4_9 : inTable known4 (scanBits {5,2,17} 696894842 [6,7,8,9,15,16,18,19,20,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers4_10 : inTable known4 (scanBits {4,2,17} 748791147 [6,7,8,9,15,16,18,19,20,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers4_11 : inTable known4 (scanBits {5,4,2,17} 679576938 [6,7,8,9,15,16,18,19,20,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers4_12 : inTable known4 (scanBits {3,2,17} 757711987 [6,7,8,9,15,16,18,19,20,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers4_13 : inTable known4 (scanBits {5,3,2,17} 688505970 [6,7,8,9,15,16,18,19,20,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers4_14 : inTable known4 (scanBits {4,3,2,17} 740394083 [6,7,8,9,15,16,18,19,20,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers4_15 : inTable known4 (scanBits {5,4,3,2,17} 671188066 [6,7,8,9,15,16,18,19,20,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers4_16 : inTable known4 (scanBits {1,17} 768275897 [6,7,8,9,15,16,18,19,20,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers4_17 : inTable known4 (scanBits {5,1,17} 701027768 [6,7,8,9,15,16,18,19,20,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers4_18 : inTable known4 (scanBits {4,1,17} 750957993 [6,7,8,9,15,16,18,19,20,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers4_19 : inTable known4 (scanBits {5,4,1,17} 683709864 [6,7,8,9,15,16,18,19,20,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers4_20 : inTable known4 (scanBits {3,1,17} 759878833 [6,7,8,9,15,16,18,19,20,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers4_21 : inTable known4 (scanBits {5,3,1,17} 692638896 [6,7,8,9,15,16,18,19,20,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers4_22 : inTable known4 (scanBits {4,3,1,17} 742560929 [6,7,8,9,15,16,18,19,20,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers4_23 : inTable known4 (scanBits {5,4,3,1,17} 675320992 [6,7,8,9,15,16,18,19,20,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers4_24 : inTable known4 (scanBits {2,1,17} 763946297 [6,7,8,9,15,16,18,19,20,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers4_25 : inTable known4 (scanBits {5,2,1,17} 696829240 [6,7,8,9,15,16,18,19,20,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers4_26 : inTable known4 (scanBits {4,2,1,17} 746628393 [6,7,8,9,15,16,18,19,20,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers4_27 : inTable known4 (scanBits {5,4,2,1,17} 679511336 [6,7,8,9,15,16,18,19,20,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers4_28 : inTable known4 (scanBits {3,2,1,17} 755549233 [6,7,8,9,15,16,18,19,20,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers4_29 : inTable known4 (scanBits {5,3,2,1,17} 688440368 [6,7,8,9,15,16,18,19,20,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers4_30 : inTable known4 (scanBits {4,3,2,1,17} 738231329 [6,7,8,9,15,16,18,19,20,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers4_31 : inTable known4 (scanBits {5,4,3,2,1,17} 671122464 [6,7,8,9,15,16,18,19,20,21,22,23,24]) = true := by decide

private theorem verified4 : inTable known4 (candidateBits (17,27)) = true := by
  change inTable known4 (scanBits { 17 } 803993083 [1,2,3,4,5,6,7,8,9,15,16,18,19,20,21,22,23,24]) = true
  exact (joinGood (joinGood (joinGood (joinGood (joinGood covers4_0 covers4_1) (joinGood covers4_2 covers4_3)) (joinGood (joinGood covers4_4 covers4_5) (joinGood covers4_6 covers4_7))) (joinGood (joinGood (joinGood covers4_8 covers4_9) (joinGood covers4_10 covers4_11)) (joinGood (joinGood covers4_12 covers4_13) (joinGood covers4_14 covers4_15)))) (joinGood (joinGood (joinGood (joinGood covers4_16 covers4_17) (joinGood covers4_18 covers4_19)) (joinGood (joinGood covers4_20 covers4_21) (joinGood covers4_22 covers4_23))) (joinGood (joinGood (joinGood covers4_24 covers4_25) (joinGood covers4_26 covers4_27)) (joinGood (joinGood covers4_28 covers4_29) (joinGood covers4_30 covers4_31)))))


def isZeroBlock (B : Block) : Prop :=
  (∀ i ∈ B.1, ∀ j ∈ B.2, AG25.zeroAt i j) ∧ B.1.Nonempty ∧ B.2.Nonempty ∧
  (∀ i, (∀ j ∈ B.2, AG25.zeroAt i j) → i ∈ B.1) ∧
  (∀ j, (∀ i ∈ B.1, AG25.zeroAt i j) → j ∈ B.2)

def eligible (p : Fin 25 × Fin 30) (B : Block) : Prop :=
  isZeroBlock B ∧ 0 ∉ B.1 ∧ p.1 ∈ B.1 ∧ p.2 ∈ B.2

def best (p : Fin 25 × Fin 30) (B : Block) : Prop :=
  eligible p B ∧ ∀ C, eligible p C → gain C ≤ gain B

def Apart (B C : Block) : Prop :=
  ∀ i ∈ B.1 ∩ C.1, ∀ j ∈ B.2 ∩ C.2, i ∈ opening.1 ∧ j ∈ opening.2

instance (B C : Block) : Decidable (Apart B C) := by
  unfold Apart
  infer_instance


private def example0 : Block := ({2,4,10,12,15,24},{1,3,6,10,15,18,20,21,26})

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem witness0 : eligible (2,18) example0 ∧ gain example0 = 54 := by
  refine ⟨⟨⟨?_, ⟨2, by decide⟩, ⟨18, by decide⟩, ?_, ?_⟩, by decide, by decide, by decide⟩, by decide⟩ <;> dsimp only [AG25.zeroAt] <;> decide

private def example1 : Block := ({7,10,11,16,17,20},{3,4,5,7,13,14,16,21,25})

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem witness1 : eligible (11,7) example1 ∧ gain example1 = 54 := by
  refine ⟨⟨⟨?_, ⟨11, by decide⟩, ⟨7, by decide⟩, ?_, ?_⟩, by decide, by decide, by decide⟩, by decide⟩ <;> dsimp only [AG25.zeroAt] <;> decide

private def example4 : Block := ({3,4,8,17,21,22},{0,5,6,10,12,16,17,22,27})

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem witness4 : eligible (17,27) example4 ∧ gain example4 = 54 := by
  refine ⟨⟨⟨?_, ⟨17, by decide⟩, ⟨27, by decide⟩, ?_, ?_⟩, by decide, by decide, by decide⟩, by decide⟩ <;> dsimp only [AG25.zeroAt] <;> decide

private theorem memberFromBest {table : List Block} {p : Fin 25 × Fin 30} {B W : Block}
    (witness : eligible p W ∧ gain W = 54)
    (cert : inTable table (candidateBits p) = true) (h : best p B) :
    B ∈ table := by
  obtain ⟨⟨z,_,_,_,maxCols⟩,noZero,pr,pc⟩ := h.1
  have ge : 54 ≤ gain B := witness.2 ▸ h.2 W witness.1
  have mem : B ∈ candidateBits p := by
    rw [candidateBits_eq]
    exact complete p B z maxCols noZero pr pc ge
  exact of_decide_eq_true (List.all_eq_true.mp cert B mem)


set_option maxRecDepth 16384 in
set_option maxHeartbeats 18000000 in
private theorem obstruction : ¬ ∃ B ∈ known0, ∃ C ∈ known1, ∃ D ∈ known4,
    Apart B C ∧ Apart B D ∧ Apart C D := by decide

theorem refutation : ¬ ∃ B C D : Block, best (2,18) B ∧ best (11,7) C ∧ best (17,27) D ∧
    Apart B C ∧ Apart B D ∧ Apart C D := by
  rintro ⟨B,C,D,hB,hC,hD,hBC,hBD,hCD⟩
  exact obstruction ⟨B,memberFromBest witness0 verified0 hB,
    C,memberFromBest witness1 verified1 hC,
    D,memberFromBest witness4 verified4 hD,hBC,hBD,hCD⟩

end R8Three

theorem OG.See4b7f8cb202848af7a6b2d2d2c74ea7 :
    ¬ (let M : List ℕ := [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
      let R := Finset (Fin 25) × Finset (Fin 30)
      let zero := fun (i : Fin 25) (j : Fin 30) => (M.getD i.val 0).testBit j.val = false
      let area := fun r : R => r.1.card * r.2.card
      let block := fun r : R => (∀ i ∈ r.1, ∀ j ∈ r.2, zero i j) ∧ r.1.Nonempty ∧ r.2.Nonempty ∧ (∀ i, (∀ j ∈ r.2, zero i j) → i ∈ r.1) ∧ (∀ j, (∀ i ∈ r.1, zero i j) → j ∈ r.2)
      let A : R := ({0,1,5,6,13,23}, {2,4,7,8,12,19,23,24,28})
      let gain := fun B : R => area B - (B.1 ∩ A.1).card * (B.2 ∩ A.2).card
      let ok := fun (p : Fin 25 × Fin 30) (B : R) => block B ∧ 0 ∉ B.1 ∧ p.1 ∈ B.1 ∧ p.2 ∈ B.2
      let p : Fin 6 → Fin 25 × Fin 30 := ![(2,18),(11,7),(12,12),(14,24),(17,27),(20,9)]
      let best := fun (i : Fin 6) (B : R) => ok (p i) B ∧ ∀ C, ok (p i) C → gain C ≤ gain B
      let apart := fun B C : R => ∀ r ∈ B.1 ∩ C.1, ∀ c ∈ B.2 ∩ C.2, r ∈ A.1 ∧ c ∈ A.2
      ∃ B C D : R, best 0 B ∧ best 1 C ∧ best 4 D ∧ apart B C ∧ apart B D ∧ apart C D) := by
  exact R8Three.refutation
