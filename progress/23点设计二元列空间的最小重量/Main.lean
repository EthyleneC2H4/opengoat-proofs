import Mathlib
-- Codex-assisted extension of the rank statement.
namespace Blocks23
open Finset Matrix
abbrev Pt := Fin 23
abbrev Block := Fin 253
abbrev V := Finset Pt
abbrev Design := Block → V
abbrev K := ZMod 2

def freq (S : Design) (U : V) : ℕ := (univ.filter (fun b => U ⊆ S b)).card
def hits (S : Design) (T : V) (b : Block) := (T ∩ S b).card

variable (S : Design)
variable (size : ∀ b, (S b).card = 7)
variable (unique4 : ∀ U : V, U.card = 4 → ∃! b, U ⊆ S b)

include size in
lemma down (k r : ℕ) (h : ∀ U : V, U.card = k+1 → freq S U = r)
    (U : V) (hu : U.card = k) :
    freq S U * (7-k) = (23-k)*r := by
  let f (b : Block) (x : Pt) : ℕ := if insert x U ⊆ S b then 1 else 0
  have rows (b : Block) :
      ∑ x ∈ Uᶜ, f b x = (if U ⊆ S b then 1 else 0) * (7-k) := by
    unfold f
    rw [← Finset.card_filter]
    by_cases hb : U ⊆ S b
    · have eq : Uᶜ.filter (fun x => insert x U ⊆ S b) = S b \ U := by
        ext x
        simp [Finset.insert_subset_iff,hb,and_comm]
      rw [eq,card_sdiff_of_subset hb,size,hu,ite_eq_left hb,one_mul]
    · simp [Finset.insert_subset_iff,hb]
  have cols (x : Pt) (hx : x ∈ Uᶜ) : ∑ b, f b x = r := by
    unfold f
    rw [← Finset.card_filter]
    exact h _ ((card_insert_of_notMem (mem_compl.mp hx)).trans (by rw [hu]))
  calc
    _ = ∑ b, ∑ x ∈ Uᶜ, f b x := by
      simp_rw [rows]
      rw [← Finset.sum_mul,← Finset.card_filter]
      rfl
    _ = ∑ x ∈ Uᶜ, r := by rw [sum_comm];exact sum_congr rfl cols
    _ = _ := by simp [card_compl, Pt,hu]

include unique4 in
lemma four (U : V) (hu : U.card = 4) : freq S U = 1 := by
  obtain ⟨b,hb,ub⟩ := unique4 U hu
  unfold freq
  rw [card_eq_one]
  exact ⟨b,by ext c; simp only [mem_filter,mem_univ,true_and,mem_singleton]; exact ⟨ub c,fun e => e.symm ▸ hb⟩⟩

include unique4 size in
lemma three (U : V) (hu : U.card = 3) : freq S U = 5 := by
  have := down S size 3 1 (four S unique4) U hu
  omega

include unique4 size in
lemma two (U : V) (hu : U.card = 2) : freq S U = 21 := by
  have := down S size 2 5 (three S size unique4) U hu
  omega

include unique4 size in
lemma one (U : V) (hu : U.card = 1) : freq S U = 77 := by
  have := down S size 1 21 (two S size unique4) U hu
  omega

-- Count incident pairs (k-subset, block) in either order.
lemma moment (k r : ℕ) (h : ∀ U : V, U.card = k → freq S U = r) (T : V) :
    ∑ b, (hits S T b).choose k = T.card.choose k * r := by
  let f (b : Block) (U : V) : ℕ := if U ⊆ S b then 1 else 0
  have row (b : Block) :
      (hits S T b).choose k = ∑ U ∈ powersetCard k T, f b U := by
    unfold f hits
    rw [← card_powersetCard,← card_filter]
    congr 1
    ext U
    simp only [mem_powersetCard,mem_filter,subset_inter_iff]
    tauto
  simp_rw [row]
  rw [sum_comm]
  calc
    _ = ∑ _U ∈ powersetCard k T, r := by
      apply sum_congr rfl
      intro U hU
      unfold f
      rw [← card_filter]
      exact h U (mem_powersetCard.mp hU).2
    _ = _ := by simp [card_powersetCard]

include unique4 in
lemma inter_size (a b : Block) (h : b ≠ a) : hits S (S a) b ≤ 3 := by
  by_contra! big
  obtain ⟨U,hu,hc⟩ := exists_subset_card_eq (s := S a ∩ S b) (n := 4) big
  obtain ⟨d,_,hd⟩ := unique4 U hc
  exact h ((hd b (hu.trans inter_subset_right)).trans (hd a (hu.trans inter_subset_left)).symm)
def mat : Matrix Pt Block K := Matrix.of fun p b => if p ∈ S b then 1 else 0

include size unique4 in
lemma odd_inter (a b : Block) : ((hits S (S a) b : ℕ) : K) = 1 := by
  by_cases h : b = a
  · subst b
    rw [hits, inter_self, size]
    decide
  let M := hits S (S a)
  let B := (univ : Finset Block).erase a
  have cnt (k r : ℕ) (hf : ∀ U : V, U.card = k → freq S U = r) :
      (∑ i ∈ B, (M i).choose k) + (7).choose k = (7).choose k*r := by
    have eq := moment S k r hf (S a)
    rw [← sum_erase_add _ _ (mem_univ a)] at eq
    have self : hits S (S a) a = 7 := by rw [hits, inter_self, size]
    rw [self,size] at eq
    exact eq
  have c1 := cnt 1 77 (one S size unique4)
  have c2 := cnt 2 21 (two S size unique4)
  have c3 := cnt 3 5 (three S size unique4)
  have pop : B.card = 252 := by simp [B,Block]
  let left (i : Block) := 6*(M i).choose 3 + 3*(M i).choose 1
  let right (i : Block) := 3 + 4*(M i).choose 2
  have balance : ∑ i ∈ B, left i = ∑ i ∈ B, right i := by
    simp only [left,right,sum_add_distrib,← Finset.mul_sum,sum_const,pop,smul_eq_mul]
    change (∑ i ∈ B, (M i).choose 1) + 7 = 7*77 at c1
    change (∑ i ∈ B, (M i).choose 2) + 21 = 21*21 at c2
    change (∑ i ∈ B, (M i).choose 3) + 35 = 35*5 at c3
    omega
  have per (i) (hi : i ∈ B) : left i ≤ right i ∧
      (left i = right i → (M i : K) = 1) := by
    have le : M i ≤ 3 := inter_size S unique4 a i (mem_erase.mp hi).1
    unfold left right
    generalize M i = z at *
    interval_cases z <;> decide
  have hb : b ∈ B := by simp [B,h]
  have eq : left b = right b := by
    by_contra ne
    have less := Finset.sum_lt_sum (s := B) (fun i h => (per i h).1)
      ⟨b,hb,lt_of_le_of_ne (per b hb).1 ne⟩
    exact less.ne balance
  exact (per b hb).2 eq

include size unique4 in
lemma upper : (mat S).rank ≤ 12 := by
  have gram : (mat S)ᵀ * mat S = vecMulVec (fun _ : Block => (1:K)) (fun _ => 1) := by
    ext a b
    rw [Matrix.mul_apply]
    calc
      _ = ∑ i : Pt, if i ∈ S a ∩ S b then (1 : K) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases ha : i ∈ S a <;> by_cases hb : i ∈ S b <;> simp [mat,ha,hb]
      _ = 1 := by
        rw [Finset.sum_boole]
        have e : (univ.filter (fun i => i ∈ S a ∩ S b)) = S a ∩ S b := by ext; simp
        rw [e];exact odd_inter S size unique4 a b
      _ = _ := by change (1:K) = 1 * 1; rw [one_mul]
  have q := Matrix.rank_mul_ge (mat S)ᵀ (mat S)
  rw [Matrix.rank_transpose,gram,show Fintype.card Pt = 23 by simp [Pt]] at q
  have z := Matrix.rank_vecMulVec_le (fun _ : Block => (1:K)) (fun _ : Block => (1:K))
  omega

-- A set with all even block intersections is empty if it has size at most seven.
include size unique4 in
lemma small_even (U : V) (small : U.card ≤ 7) (h : ∀ b, (hits S U b : K) = 0) :
    U = ∅ := by
  have e1 := moment S 1 77 (one S size unique4) U
  have e2 := moment S 2 21 (two S size unique4) U
  have e3 := moment S 3 5 (three S size unique4) U
  have e4 := moment S 4 1 (four S unique4) U
  have per (b : Block) : (hits S U b).choose 1 ≤ 2*(hits S U b).choose 2 ∧
      (hits S U b).choose 3 ≤ 4*(hits S U b).choose 4 := by
    have le : hits S U b ≤ 7 := (card_le_card inter_subset_left).trans small
    have t := h b
    generalize hits S U b = r at le t ⊢
    interval_cases r <;> first | decide | exfalso; exact (by decide : ¬ _) t
  have le12 := Finset.sum_le_sum (s := univ) (fun b _ => (per b).1)
  have le34 := Finset.sum_le_sum (s := univ) (fun b _ => (per b).2)
  rw [e1,← Finset.mul_sum,e2] at le12
  rw [e3,← Finset.mul_sum,e4] at le34
  apply Finset.card_eq_zero.mp
  generalize U.card = r at small le12 le34 ⊢
  interval_cases r <;> first | rfl | (norm_num [Nat.choose] at le12; done) | norm_num [Nat.choose] at le34


def chi (U : V) : Pt → K := fun p => if p ∈ U then 1 else 0

def syndrome (U : V) := (mat S)ᵀ.mulVecLin (chi U)

lemma parity (U : V) (b : Block) : syndrome S U b = (hits S U b : K) := by
  unfold syndrome
  rw [mulVecLin_apply,mulVec_apply]
  change (∑ x : Pt, mat S x b * chi U x) = _
  calc
    _ = ∑ x : Pt, if x ∈ U ∩ S b then (1 : K) else 0 := by
      refine sum_congr rfl fun x _ => ?_
      by_cases a : x ∈ S b <;> by_cases c : x ∈ U <;> simp [mat,chi,a,c]
    _ = _ := by
      rw [Finset.sum_boole]
      have e : univ.filter (fun i => i ∈ U ∩ S b) = U ∩ S b := by ext; simp
      rw [e]; rfl

include size unique4 in
lemma determined (U V : Finset Pt) (small : (U ∪ V).card ≤ 7)
    (eq : syndrome S U = syndrome S V) : U = V := by
  let D := (U \ V) ∪ (V \ U)
  have sub : D ⊆ U ∪ V :=
    union_subset (sdiff_subset.trans subset_union_left) (sdiff_subset.trans subset_union_right)
  have bits : chi D = chi U + chi V := by
    funext x
    by_cases h : x ∈ U <;> by_cases j : x ∈ V <;>
      simp [chi,D,h,j,CharTwo.add_self_eq_zero]
  have z : D = ∅ := by
    apply small_even S size unique4 D ((card_le_card sub).trans small)
    intro b
    rw [← parity]
    change (mat S)ᵀ.mulVecLin (chi D) b = _
    rw [bits,map_add,Pi.add_apply]
    change syndrome S U b + syndrome S V b = _
    rw [eq,CharTwo.add_self_eq_zero]
  ext x
  have hx : x ∉ D := by rw [z];simp
  simp only [D,mem_union,mem_sdiff] at hx
  tauto

-- All triples on 22 points with one optional distinguished point.
-- Their pairwise unions have size at most seven.
set_option maxHeartbeats 800000 in
include size unique4 in
lemma lower : 12 ≤ (mat S).rank := by
  classical
  let P := (Finset.univ : V).erase 0
  let W := powersetCard 3 P
  let U : Bool × ↥W → V := fun x => if x.1 then insert 0 x.2.1 else x.2.1
  have no (X : ↥W) : (0:Pt) ∉ X.val := fun e =>
    (mem_erase.mp ((mem_powersetCard.mp X.property).1 e)).1 rfl
  have ct (X : ↥W) : X.val.card = 3 := (mem_powersetCard.mp X.property).2
  have sub (x : Bool × ↥W) : U x ⊆ insert 0 x.2.1 := by
    unfold U; split
    · exact Subset.rfl
    · exact subset_insert _ _
  have few (x y : Bool × ↥W) : (U x ∪ U y).card ≤ 7 := by
    have p : U x ∪ U y ⊆ insert 0 (x.2.1 ∪ y.2.1) :=
      union_subset ((sub x).trans (insert_subset_insert _ subset_union_left))
        ((sub y).trans (insert_subset_insert _ subset_union_right))
    have s := card_union_le x.2.1 y.2.1
    rw [ct,ct] at s
    exact (card_le_card p).trans ((card_insert_le ..).trans (by omega))
  have hd (x : Bool × ↥W) : (0:Pt) ∈ U x ↔ x.1 = true := by
    have hn := no x.2
    by_cases e : x.1 = true
    · simp [U,e]
    · simp [U,e,hn]
  have er (x : Bool × ↥W) : (U x).erase 0 = x.2.1 := by
    unfold U; split <;> simp [no,Finset.erase_eq_of_notMem]
  let v : Bool × ↥W → LinearMap.range (mat S)ᵀ.mulVecLin :=
    fun x => ⟨syndrome S (U x),chi (U x),rfl⟩
  have inj : Function.Injective v := by
    intro x y h
    have es := congrArg (fun z : LinearMap.range (mat S)ᵀ.mulVecLin => (z : Block → K)) h
    have e := determined S size unique4 (U x) (U y) (few x y) es
    apply Prod.ext
    · have g := (hd x).symm.trans ((show (0:Pt) ∈ U x ↔ 0 ∈ U y by rw [e]).trans (hd y))
      exact Bool.eq_iff_iff.mpr g
    · exact Subtype.ext ((er x).symm.trans ((congrArg (fun A : V => A.erase 0) e).trans (er y)))
  have c := Fintype.card_le_of_injective v inj
  have pop : Fintype.card (Bool × ↥W) = 3080 := by
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,card_powersetCard]
    have cp : P.card = 22 := by simp [P,Pt]
    rw [cp];decide
  rw [pop,Module.card_eq_pow_finrank (K := K),ZMod.card] at c
  change 3080 ≤ 2 ^ (mat S)ᵀ.rank at c
  rw [Matrix.rank_transpose] at c
  by_contra! bad
  have z := c.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show (mat S).rank ≤ 11 by omega))
  norm_num at z

end Blocks23


-- Further properties of the same 23 by 253 incidence matrix.  These
-- lemmas go beyond the statement sent to the checker.
namespace Blocks23
open Finset Matrix
variable (S : Design)
variable (size : ∀ b, (S b).card = 7)
variable (unique4 : ∀ U : V, U.card = 4 → ∃! b, U ⊆ S b)

def vr (v : Pt → K) := (univ : V).filter (fun i => v i ≠ 0)
def weight (v : Pt → K) := (vr v).card

lemma bits_eq (v : Pt → K) : chi (vr v) = v := by
  have twoBits : ∀ z : K, z = 0 ∨ z = 1 := by decide
  funext i
  rcases twoBits (v i) with e|e <;> simp [chi,vr,e]

lemma col_bits (b : Block) : chi (S b) = (mat S).col b := rfl

lemma col_mem (b : Block) : (mat S).col b ∈ LinearMap.range (mat S).mulVecLin := by
  rw [Matrix.range_mulVecLin]
  exact Submodule.subset_span (Set.mem_range_self b)

include size in
lemma col_size (b : Block) : weight ((mat S).col b) = 7 := by
  have h : vr ((mat S).col b) = S b := by
    ext i
    by_cases e : i ∈ S b <;> simp [vr,mat,e]
  rw [weight,h,size]

include size unique4 in
lemma constant_parity (v : Pt → K) (hv : v ∈ LinearMap.range (mat S).mulVecLin) :
    ∃ z : K, ∀ b, (hits S (vr v) b : K) = z := by
  obtain ⟨u,hu⟩ := hv
  have gram (a b : Block) : ((mat S)ᵀ * mat S) a b = 1 := by
    have h := parity S (S b) a
    rw [odd_inter S size unique4 b a,syndrome,col_bits,mulVecLin_apply] at h
    exact h
  refine ⟨∑ c, u c,fun b => ?_⟩
  rw [← parity,syndrome,bits_eq,← hu,mulVecLin_apply,mulVecLin_apply,mulVec_mulVec]
  change (∑ c, ((mat S)ᵀ * mat S) b c * u c) = _
  simp [gram]

-- A set with at most seven points overlaps some block in at least
-- min(4,|U|) points, directly by the four-subset property.
include size unique4 in
lemma neighbor (U : V) (hs : U.card ≤ 7) :
    ∃ b, ((U \ S b) ∪ (S b \ U)).card ≤ 7 := by
  have h : ∃ b, min 4 U.card ≤ (U ∩ S b).card := by
    obtain ⟨V₀,h₁,h₂⟩ := exists_subset_card_eq (min_le_right 4 U.card)
    obtain ⟨T,h₃,_,ht⟩ := exists_subsuperset_card_eq (subset_univ V₀)
      (show V₀.card ≤ 4 by omega) (by simp [Pt])
    obtain ⟨b,hb,_⟩ := unique4 T ht
    exact ⟨b,h₂ ▸ card_le_card (subset_inter h₁ (h₃.trans hb))⟩
  obtain ⟨b,hb⟩ := h
  refine ⟨b,(card_union_le _ _).trans ?_⟩
  have a := card_sdiff_add_card_inter U (S b)
  have c := card_sdiff_add_card_inter (S b) U
  rw [size,inter_comm (S b)] at c
  omega

include size unique4 in
theorem short_iff (v : Pt → K) :
    (v ∈ LinearMap.range (mat S).mulVecLin ∧ v ≠ 0 ∧ weight v ≤ 7) ↔
    ∃ b, v = (mat S).col b := by
  constructor
  · rintro ⟨hv,hne,hs⟩
    change (vr v).card ≤ 7 at hs
    obtain ⟨z,hz⟩ := constant_parity S size unique4 v hv
    have twoBits : ∀ a : K, a = 0 ∨ a = 1 := by decide
    rcases twoBits z with rfl|rfl
    · have em := small_even S size unique4 (vr v) hs hz
      have he := bits_eq v
      rw [em] at he
      exact (hne (by rw [← he];funext i;simp [chi])).elim
    obtain ⟨b,hb⟩ := neighbor S size unique4 (vr v) hs
    let T := (vr v \ S b) ∪ (S b \ vr v)
    have add : chi T = chi (vr v) + chi (S b) := by
      funext i
      by_cases h : i ∈ vr v <;> by_cases k : i ∈ S b <;>
        simp [chi,T,h,k,CharTwo.add_self_eq_zero]
    have em : T = ∅ := by
      apply small_even S size unique4 T hb
      intro c
      rw [← parity,syndrome,add,map_add,Pi.add_apply]
      change syndrome S (vr v) c + syndrome S (S b) c = _
      rw [parity,parity,hz,odd_inter S size unique4,CharTwo.add_self_eq_zero]
    have eq : vr v = S b := by
      ext p
      have no : p ∉ T := by rw [em];simp
      simp only [T,mem_union,mem_sdiff] at no
      tauto
    exact ⟨b,by rw [← bits_eq v,eq,col_bits]⟩
  · rintro ⟨b,rfl⟩
    have h := col_size S size b
    refine ⟨col_mem S b,?_,h.le⟩
    intro he
    rw [he] at h
    simp [weight,vr] at h

include size unique4 in
theorem minimum_weight :
    IsLeast {k : ℕ | ∃ v ∈ LinearMap.range (mat S).mulVecLin, v ≠ 0 ∧ weight v = k} 7 := by
  constructor
  · have hx := (short_iff S size unique4 ((mat S).col 0)).mpr ⟨0,rfl⟩
    exact ⟨_,hx.1,hx.2.1,col_size S size 0⟩
  · rintro k ⟨v,hv,hn,rfl⟩
    by_contra! h
    obtain ⟨b,rfl⟩ := (short_iff S size unique4 v).mp ⟨hv,hn,h.le⟩
    rw [col_size S size] at h
    exact (lt_irrefl _) h
end Blocks23
#print axioms Blocks23.short_iff
#print axioms Blocks23.minimum_weight
