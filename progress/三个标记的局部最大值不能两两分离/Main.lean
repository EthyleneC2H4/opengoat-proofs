import Mathlib

/-!
Local refutation for marks 3, 4, and 5 in the zero-rectangle model from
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

private def known3 : List Block := [({7,11,14,17,19,21},{0,3,5,8,14,16,17,24,25}),({7,10,14,15,19,22},{1,3,5,9,12,17,20,24,25}),({9,11,14,15,17,22},{3,5,6,13,17,19,22,24,25}),({2,3,10,14,18,24},{1,6,9,14,15,16,20,24,26}),({11,14,17,18,21,24},{0,6,8,14,16,22,24,25,26}),({10,14,17,19,21,22},{3,5,12,16,17,23,24,25,26}),({7,9,11,14,21,22},{0,3,5,11,17,22,24,25,28}),({2,3,7,14,18,19},{0,1,9,11,14,16,20,24,29}),({7,9,10,14,15,17},{1,3,5,13,15,17,24,25,29})]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers3_0 : inTable known3 (scanBits {14} 937163631 [7,9,10,11,13,15,17,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers3_1 : inTable known3 (scanBits {6,14} 865844045 [7,9,10,11,13,15,17,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers3_2 : inTable known3 (scanBits {5,14} 869914990 [7,9,10,11,13,15,17,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers3_3 : inTable known3 (scanBits {6,5,14} 865704268 [7,9,10,11,13,15,17,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers3_4 : inTable known3 (scanBits {3,14} 895212135 [7,9,10,11,13,15,17,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers3_5 : inTable known3 (scanBits {6,3,14} 823892549 [7,9,10,11,13,15,17,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers3_6 : inTable known3 (scanBits {5,3,14} 827971686 [7,9,10,11,13,15,17,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers3_7 : inTable known3 (scanBits {6,5,3,14} 823760964 [7,9,10,11,13,15,17,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers3_8 : inTable known3 (scanBits {2,14} 899279723 [7,9,10,11,13,15,17,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers3_9 : inTable known3 (scanBits {6,2,14} 832154441 [7,9,10,11,13,15,17,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers3_10 : inTable known3 (scanBits {5,2,14} 832162154 [7,9,10,11,13,15,17,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers3_11 : inTable known3 (scanBits {6,5,2,14} 832145736 [7,9,10,11,13,15,17,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers3_12 : inTable known3 (scanBits {3,2,14} 890882659 [7,9,10,11,13,15,17,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers3_13 : inTable known3 (scanBits {6,3,2,14} 823757377 [7,9,10,11,13,15,17,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers3_14 : inTable known3 (scanBits {5,3,2,14} 823773282 [7,9,10,11,13,15,17,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers3_15 : inTable known3 (scanBits {6,5,3,2,14} 823756864 [7,9,10,11,13,15,17,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers3_16 : inTable known3 (scanBits {1,14} 903541549 [7,9,10,11,13,15,17,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers3_17 : inTable known3 (scanBits {6,1,14} 832221965 [7,9,10,11,13,15,17,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers3_18 : inTable known3 (scanBits {5,1,14} 836292908 [7,9,10,11,13,15,17,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers3_19 : inTable known3 (scanBits {6,5,1,14} 832082188 [7,9,10,11,13,15,17,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers3_20 : inTable known3 (scanBits {3,1,14} 895144485 [7,9,10,11,13,15,17,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers3_21 : inTable known3 (scanBits {6,3,1,14} 823824901 [7,9,10,11,13,15,17,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers3_22 : inTable known3 (scanBits {5,3,1,14} 827904036 [7,9,10,11,13,15,17,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers3_23 : inTable known3 (scanBits {6,5,3,1,14} 823693316 [7,9,10,11,13,15,17,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers3_24 : inTable known3 (scanBits {2,1,14} 899212073 [7,9,10,11,13,15,17,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers3_25 : inTable known3 (scanBits {6,2,1,14} 832086793 [7,9,10,11,13,15,17,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers3_26 : inTable known3 (scanBits {5,2,1,14} 832094504 [7,9,10,11,13,15,17,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers3_27 : inTable known3 (scanBits {6,5,2,1,14} 832078088 [7,9,10,11,13,15,17,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers3_28 : inTable known3 (scanBits {3,2,1,14} 890815009 [7,9,10,11,13,15,17,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers3_29 : inTable known3 (scanBits {6,3,2,1,14} 823689729 [7,9,10,11,13,15,17,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers3_30 : inTable known3 (scanBits {5,3,2,1,14} 823705632 [7,9,10,11,13,15,17,18,19,21,22,23,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers3_31 : inTable known3 (scanBits {6,5,3,2,1,14} 823689216 [7,9,10,11,13,15,17,18,19,21,22,23,24]) = true := by decide

private theorem verified3 : inTable known3 (candidateBits (14,24)) = true := by
  change inTable known3 (scanBits { 14 } 937163631 [1,2,3,5,6,7,9,10,11,13,15,17,18,19,21,22,23,24]) = true
  exact (joinGood (joinGood (joinGood (joinGood (joinGood covers3_0 covers3_1) (joinGood covers3_2 covers3_3)) (joinGood (joinGood covers3_4 covers3_5) (joinGood covers3_6 covers3_7))) (joinGood (joinGood (joinGood covers3_8 covers3_9) (joinGood covers3_10 covers3_11)) (joinGood (joinGood covers3_12 covers3_13) (joinGood covers3_14 covers3_15)))) (joinGood (joinGood (joinGood (joinGood covers3_16 covers3_17) (joinGood covers3_18 covers3_19)) (joinGood (joinGood covers3_20 covers3_21) (joinGood covers3_22 covers3_23))) (joinGood (joinGood (joinGood covers3_24 covers3_25) (joinGood covers3_26 covers3_27)) (joinGood (joinGood covers3_28 covers3_29) (joinGood covers3_30 covers3_31)))))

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

private def known5 : List Block := [({7,9,14,15,20,22},{1,3,5,9,11,13,17,22,25}),({7,8,14,18,20,24},{1,8,9,13,14,16,20,22,25}),({7,12,14,15,18,20},{1,8,9,11,15,17,20,22,25}),({8,10,14,18,19,20},{1,2,9,14,16,17,20,23,25}),({8,9,10,19,20,21},{2,5,9,10,14,17,21,23,25}),({3,10,18,19,20,24},{1,2,7,9,10,14,16,20,26}),({2,12,15,19,20,24},{1,3,8,9,10,19,20,21,26}),({3,12,15,18,20,22},{1,4,9,10,11,17,20,22,26}),({2,14,16,19,20,22},{3,5,9,11,16,19,20,23,26}),({10,14,16,18,20,24},{2,9,13,14,15,16,20,25,26}),({12,14,15,19,20,22},{1,3,9,11,17,19,20,25,26}),({10,14,16,19,20,21},{2,3,5,9,14,16,23,25,26}),({10,12,18,19,20,22},{1,7,9,10,17,20,23,25,26}),({2,3,7,16,20,21},{4,5,9,11,14,15,16,21,27}),({3,8,9,15,19,20},{1,2,5,9,10,17,19,21,27}),({2,3,8,19,20,24},{1,9,10,14,16,19,20,21,27}),({7,8,15,18,20,22},{1,4,9,13,17,20,22,25,27}),({7,9,15,16,20,21},{3,5,9,11,15,21,22,25,27}),({2,3,15,19,20,22},{1,5,9,10,11,19,20,26,27}),({2,7,10,14,20,24},{1,3,9,13,14,15,16,20,28}),({2,3,7,8,10,20},{1,4,5,9,14,16,20,21,28}),({7,8,10,14,20,22},{1,5,9,13,16,17,20,25,28}),({7,9,10,12,20,24},{1,3,7,9,14,15,21,25,28}),({7,9,12,14,20,21},{3,9,11,14,15,17,22,25,28}),({2,3,10,12,20,24},{1,9,10,14,15,20,21,26,28})]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers5_0 : inTable known5 (scanBits {20} 519827390 [8,9,10,12,13,14,15,16,18,19,21,22,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers5_1 : inTable known5 (scanBits {7,20} 443804602 [8,9,10,12,13,14,15,16,18,19,21,22,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers5_2 : inTable known5 (scanBits {6,20} 448507804 [8,9,10,12,13,14,15,16,18,19,21,22,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers5_3 : inTable known5 (scanBits {7,6,20} 439593880 [8,9,10,12,13,14,15,16,18,19,21,22,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers5_4 : inTable known5 (scanBits {3,20} 477875894 [8,9,10,12,13,14,15,16,18,19,21,22,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers5_5 : inTable known5 (scanBits {7,3,20} 410241714 [8,9,10,12,13,14,15,16,18,19,21,22,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers5_6 : inTable known5 (scanBits {6,3,20} 406556308 [8,9,10,12,13,14,15,16,18,19,21,22,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers5_7 : inTable known5 (scanBits {7,6,3,20} 406030992 [8,9,10,12,13,14,15,16,18,19,21,22,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers5_8 : inTable known5 (scanBits {2,20} 481947450 [8,9,10,12,13,14,15,16,18,19,21,22,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers5_9 : inTable known5 (scanBits {7,2,20} 405924666 [8,9,10,12,13,14,15,16,18,19,21,22,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers5_10 : inTable known5 (scanBits {6,2,20} 414822168 [8,9,10,12,13,14,15,16,18,19,21,22,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers5_11 : inTable known5 (scanBits {7,6,2,20} 405908248 [8,9,10,12,13,14,15,16,18,19,21,22,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers5_12 : inTable known5 (scanBits {3,2,20} 473550386 [8,9,10,12,13,14,15,16,18,19,21,22,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers5_13 : inTable known5 (scanBits {7,3,2,20} 405916210 [8,9,10,12,13,14,15,16,18,19,21,22,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers5_14 : inTable known5 (scanBits {6,3,2,20} 406425104 [8,9,10,12,13,14,15,16,18,19,21,22,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers5_15 : inTable known5 (scanBits {7,6,3,2,20} 405899792 [8,9,10,12,13,14,15,16,18,19,21,22,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers5_16 : inTable known5 (scanBits {1,20} 484108220 [8,9,10,12,13,14,15,16,18,19,21,22,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers5_17 : inTable known5 (scanBits {7,1,20} 408085432 [8,9,10,12,13,14,15,16,18,19,21,22,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers5_18 : inTable known5 (scanBits {6,1,20} 412788636 [8,9,10,12,13,14,15,16,18,19,21,22,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers5_19 : inTable known5 (scanBits {7,6,1,20} 403874712 [8,9,10,12,13,14,15,16,18,19,21,22,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers5_20 : inTable known5 (scanBits {3,1,20} 475711156 [8,9,10,12,13,14,15,16,18,19,21,22,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers5_21 : inTable known5 (scanBits {7,3,1,20} 408076976 [8,9,10,12,13,14,15,16,18,19,21,22,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers5_22 : inTable known5 (scanBits {6,3,1,20} 404391572 [8,9,10,12,13,14,15,16,18,19,21,22,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers5_23 : inTable known5 (scanBits {7,6,3,1,20} 403866256 [8,9,10,12,13,14,15,16,18,19,21,22,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers5_24 : inTable known5 (scanBits {2,1,20} 479782712 [8,9,10,12,13,14,15,16,18,19,21,22,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers5_25 : inTable known5 (scanBits {7,2,1,20} 403759928 [8,9,10,12,13,14,15,16,18,19,21,22,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers5_26 : inTable known5 (scanBits {6,2,1,20} 412657432 [8,9,10,12,13,14,15,16,18,19,21,22,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers5_27 : inTable known5 (scanBits {7,6,2,1,20} 403743512 [8,9,10,12,13,14,15,16,18,19,21,22,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers5_28 : inTable known5 (scanBits {3,2,1,20} 471385648 [8,9,10,12,13,14,15,16,18,19,21,22,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers5_29 : inTable known5 (scanBits {7,3,2,1,20} 403751472 [8,9,10,12,13,14,15,16,18,19,21,22,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers5_30 : inTable known5 (scanBits {6,3,2,1,20} 404260368 [8,9,10,12,13,14,15,16,18,19,21,22,24]) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem covers5_31 : inTable known5 (scanBits {7,6,3,2,1,20} 403735056 [8,9,10,12,13,14,15,16,18,19,21,22,24]) = true := by decide

private theorem verified5 : inTable known5 (candidateBits (20,9)) = true := by
  change inTable known5 (scanBits { 20 } 519827390 [1,2,3,6,7,8,9,10,12,13,14,15,16,18,19,21,22,24]) = true
  exact (joinGood (joinGood (joinGood (joinGood (joinGood covers5_0 covers5_1) (joinGood covers5_2 covers5_3)) (joinGood (joinGood covers5_4 covers5_5) (joinGood covers5_6 covers5_7))) (joinGood (joinGood (joinGood covers5_8 covers5_9) (joinGood covers5_10 covers5_11)) (joinGood (joinGood covers5_12 covers5_13) (joinGood covers5_14 covers5_15)))) (joinGood (joinGood (joinGood (joinGood covers5_16 covers5_17) (joinGood covers5_18 covers5_19)) (joinGood (joinGood covers5_20 covers5_21) (joinGood covers5_22 covers5_23))) (joinGood (joinGood (joinGood covers5_24 covers5_25) (joinGood covers5_26 covers5_27)) (joinGood (joinGood covers5_28 covers5_29) (joinGood covers5_30 covers5_31)))))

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

private def example3 : Block := ({7,11,14,17,19,21}, {0,3,5,8,14,16,17,24,25})
private def example4 : Block := ({4,8,9,17,18,22}, {0,1,6,10,13,17,22,23,27})
private def example5 : Block := ({2,3,10,12,20,24}, {1,9,10,14,15,20,21,26,28})

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem goodExamples :
    (eligible (14,24) example3 ∧ gain example3 = 54) ∧
    (eligible (17,27) example4 ∧ gain example4 = 54) ∧
    (eligible (20,9) example5 ∧ gain example5 = 54) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨⟨?_, ⟨14, by decide⟩, ⟨24, by decide⟩, ?_, ?_⟩,
      by decide, by decide, by decide⟩, by decide⟩ <;> dsimp only [AG25.zeroAt] <;> decide
  · refine ⟨⟨⟨?_, ⟨17, by decide⟩, ⟨27, by decide⟩, ?_, ?_⟩,
      by decide, by decide, by decide⟩, by decide⟩ <;> dsimp only [AG25.zeroAt] <;> decide
  · refine ⟨⟨⟨?_, ⟨20, by decide⟩, ⟨9, by decide⟩, ?_, ?_⟩,
      by decide, by decide, by decide⟩, by decide⟩ <;> dsimp only [AG25.zeroAt] <;> decide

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
set_option maxHeartbeats 12000000 in
private theorem knownNoTriple :
    ¬ ∃ B ∈ known3, ∃ C ∈ known4, ∃ D ∈ known5, Apart B C ∧ Apart B D ∧ Apart C D := by
  decide

theorem noSimultaneousMaximizers :
    ¬ ∃ B C D : Block, best (14,24) B ∧ best (17,27) C ∧ best (20,9) D ∧
      Apart B C ∧ Apart B D ∧ Apart C D := by
  rintro ⟨B,C,D,hB,hC,hD,hBC,hBD,hCD⟩
  exact knownNoTriple ⟨B,memberFromBest goodExamples.1 verified3 hB,
    C,memberFromBest goodExamples.2.1 verified4 hC,
    D,memberFromBest goodExamples.2.2 verified5 hD,hBC,hBD,hCD⟩

end R8Three
