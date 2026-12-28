import Mathlib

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

