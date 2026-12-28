import Mathlib
import PEqualNP.Defs.BooleanMeasuresDecisionTree

-- Formalized with Codex. Use a whole batch of variables from the first
-- live term. A batch with k variables has at most 2^k - 1 continuations.
namespace SwitchFive

open PEqualNP.Library Finset
open scoped Classical
noncomputable section
abbrev R (n : ℕ) := Fin n → Option Bool
abbrev DNF (n : ℕ) := Finset (R n)
abbrev Mask (n : ℕ) := Finset (Fin n)
variable {n w d : ℕ}

def run (F : DNF n) (ρ : R n) (x : Fin n → Bool) :=
  decide (∃ T ∈ F, ∀ i, T i = none ∨ T i = some ((ρ i).getD (x i)))
def live (T ρ : R n) : Prop := ∀ i, T i = none ∨ ρ i = none ∨ ρ i = T i
def vars (T : R n) : Mask n := univ.filter fun i => T i ≠ none
def active (T ρ : R n) := (vars T).filter fun i => ρ i = none
def extR (ρ σ : R n) : Prop := ∀ i b, ρ i = some b → σ i = some b
def pick (ρ : R n) : List (R n) → R n
  | [] => fun _ => none
  | T :: F => if live T ρ then T else pick ρ F
def first (F : DNF n) (ρ : R n) : R n := pick ρ F.toList

def fixBits (ρ : R n) (A B : Mask n) : R n :=
  fun i => if i ∈ A then some (decide (i ∈ B)) else ρ i
def clearBits (ρ : R n) (A : Mask n) : R n :=
  fun i => if i ∈ A then none else ρ i
def yes (T : R n) (A : Mask n) : Mask n := A.filter fun i => T i = some true

lemma live_down {T ρ σ : R n} (e : extR ρ σ) (h : live T σ) : live T ρ := by
  intro i
  cases hx : ρ i with
  | none => exact .inr (.inl rfl)
  | some b =>
    have a := h i
    rw [e i b hx] at a
    simpa using a

lemma stable {F : DNF n} {ρ σ : R n} (e : extR ρ σ) (h : live (first F ρ) σ) :
    first F σ = first F ρ := by
  unfold first at *
  generalize F.toList = L at *
  induction L with
  | nil => rfl
  | cons T L ih =>
    by_cases hl : live T ρ
    · simp only [pick,hl,ite_true] at h
      simp [pick,hl,h]
    · have hl' : ¬live T σ := fun a => hl (live_down e a)
      simp only [pick,hl,hl',ite_false] at *
      exact ih h

lemma selected {F : DNF n} {ρ : R n} (h : ∃ T ∈ F, live T ρ) :
    first F ρ ∈ F ∧ live (first F ρ) ρ := by
  suffices ∀ L : List (R n), (∃ T ∈ L, live T ρ) → pick ρ L ∈ L ∧ live (pick ρ L) ρ by
    simpa [first] using this F.toList (by simpa)
  intro L
  induction L with
  | nil => simp
  | cons T L ih =>
    intro he
    by_cases a : live T ρ
    · simp [pick,a]
    obtain ⟨U,hU,hl⟩ := he
    rcases List.mem_cons.mp hU with rfl|hU
    · exact (a hl).elim
    obtain ⟨m,v⟩ := ih ⟨U,hU,hl⟩
    simp [pick,a,m,v]

lemma constDepth {f : (Fin n → Bool) → Bool} (b : Bool) (hb : ∀ x, f x = b)
    (d : ℕ) : DTreeDepthLE n d f := by
  induction d with
  | zero => exact ⟨b,hb⟩
  | succ d ih => rw [DTreeDepthLE]; exact .inl ih

lemma force {T ρ : R n} {F : DNF n} (h : T ∈ F)
    (fixed : ∀ i, T i = none ∨ ρ i = T i) (d : ℕ) :
    DTreeDepthLE n d (run F ρ) := by
  apply constDepth true
  intro x
  apply decide_eq_true
  refine ⟨T,h,fun i => ?_⟩
  rcases fixed i with a|a
  · exact .inl a
  · rw [a]
    cases T i <;> simp

lemma find_live {F : DNF n} {ρ : R n} (h : ¬DTreeDepthLE n d (run F ρ)) :
    first F ρ ∈ F ∧ live (first F ρ) ρ ∧ (active (first F ρ) ρ).Nonempty := by
  have anyT : ∃ T ∈ F, live T ρ := by
    by_contra hn
    apply h
    apply constDepth false
    intro x
    apply decide_eq_false
    rintro ⟨T,hm,hx⟩
    apply hn
    refine ⟨T,hm,fun i => ?_⟩
    rcases hx i with e|e
    · exact .inl e
    · rw [e]; cases ρ i <;> simp
  obtain ⟨hm,hl⟩ := selected anyT
  refine ⟨hm,hl,?_⟩
  by_contra hn
  apply h
  apply force hm
  intro i
  rcases hl i with e|e|e
  · exact .inl e
  · by_cases a : first F ρ i = none
    · exact .inl a
    · exact (hn ⟨i,by simp [active,vars,a,e]⟩).elim
  · exact .inr e

lemma branch {F : DNF n} {ρ : R n} (h : ¬DTreeDepthLE n (d+1) (run F ρ))
    {i : Fin n} (hi : ρ i = none) :
    ∃ b, ¬DTreeDepthLE n d (run F (Function.update ρ i (some b))) := by
  by_contra! he
  apply h
  rw [DTreeDepthLE]
  refine .inr ⟨i,fun b => ?_⟩
  have e : (fun x => run F ρ (Function.update x i b)) =
      run F (Function.update ρ i (some b)) := by
    funext x
    have hh (a : Fin n) : (ρ a).getD (Function.update x i b a) =
        ((Function.update ρ i (some b)) a).getD (x a) := by
      by_cases c : a = i
      · subst a; simp [hi]
      · simp [c]
    simp only [run,hh]
  rw [e]
  exact he b

lemma batch {F : DNF n} (A : Mask n) (ρ : R n)
    (hs : ∀ i ∈ A, ρ i = none) (hd : A.card ≤ d)
    (h : ¬DTreeDepthLE n d (run F ρ)) :
    ∃ B ⊆ A, ¬DTreeDepthLE n (d - A.card) (run F (fixBits ρ A B)) := by
  induction A using Finset.induction_on generalizing ρ d with
  | empty => exact ⟨∅,by simp,by simpa [fixBits]⟩
  | @insert i A hi ih =>
    rw [card_insert_of_notMem hi] at hd ⊢
    cases d with
    | zero => omega
    | succ d =>
      obtain ⟨b,hb⟩ := branch h (hs i (by simp))
      have hs' (j) (hj : j ∈ A) : Function.update ρ i (some b) j = none := by
        rw [Function.update_of_ne (by rintro rfl; exact hi hj),hs j (by simp [hj])]
      obtain ⟨B,hB,deep⟩ := ih _ hs' (by omega) hb
      let C := if b then insert i B else B
      have sub : C ⊆ insert i A := by
        unfold C; split
        · exact insert_subset_insert i hB
        · exact hB.trans (subset_insert _ _)
      have eq : fixBits ρ (insert i A) C = fixBits (Function.update ρ i (some b)) A B := by
        funext j
        by_cases hj : j = i
        · subst j
          have hh : i ∉ B := fun e => hi (hB e)
          cases b <;> simp [fixBits,C,hi,hh]
        · cases b <;> simp [fixBits,C,hj]
      exact ⟨C,sub,by rw [eq,Nat.succ_sub_succ_eq_sub]; exact deep⟩

lemma yes_sub (T : R n) (A : Mask n) : yes T A ⊆ A := filter_subset _ _

lemma yes_fix (T ρ : R n) (A : Mask n) (ha : A ⊆ vars T) (i) (hi : i ∈ A) :
    fixBits ρ A (yes T A) i = T i := by
  have ne := (mem_filter.mp (ha hi)).2
  cases he : T i with
  | none => exact (ne he).elim
  | some b => cases b <;> simp [fixBits,yes,hi,he]

lemma choose_group {F : DNF n} {ρ T : R n} (mt : T ∈ F) (hl : live T ρ)
    (hn : (active T ρ).Nonempty) (hd : 0 < d) (hb : ¬DTreeDepthLE n d (run F ρ)) :
    ∃ A B : Mask n, A ⊆ active T ρ ∧ 0 < A.card ∧ A.card ≤ d ∧
      B ∈ A.powerset.erase (yes T A) ∧
      (A.card < d → A = active T ρ ∧ ¬DTreeDepthLE n (d-A.card) (run F (fixBits ρ A B))) := by
  let U := active T ρ
  have us : U ⊆ vars T := filter_subset _ _
  by_cases hc : U.card ≤ d
  · obtain ⟨B,sub,deep⟩ := batch U ρ (fun _ h => (mem_filter.mp h).2) hc hb
    have ne : B ≠ yes T U := by
      rintro rfl
      apply deep
      apply force mt
      intro i
      by_cases e : i ∈ U
      · exact .inr (yes_fix T ρ U us i e)
      rw [fixBits,ite_eq_right e]
      rcases hl i with m|m|m
      · exact .inl m
      · by_cases a : T i = none
        · exact .inl a
        exact (e (by simp [U,active,vars,a,m])).elim
      · exact .inr m
    exact ⟨U,B,Subset.rfl,card_pos.mpr hn,hc,mem_erase.mpr ⟨ne,mem_powerset.mpr sub⟩,
      fun _ => ⟨rfl,deep⟩⟩
  · obtain ⟨A,ha,hk⟩ := exists_subset_card_eq (le_of_not_ge hc)
    have pos : 0 < A.card := by omega
    obtain ⟨i,hi⟩ := card_pos.mp pos
    have alt : ∃ B, B ∈ A.powerset.erase (yes T A) := by
      by_cases hy : yes T A = ∅
      · exact ⟨{i},mem_erase.mpr ⟨by simp [hy],mem_powerset.mpr (singleton_subset_iff.mpr hi)⟩⟩
      · exact ⟨∅,mem_erase.mpr ⟨Ne.symm hy,mem_powerset.mpr (empty_subset _)⟩⟩
    obtain ⟨B,hB⟩ := alt
    exact ⟨A,B,ha,pos,hk.le,hB,fun hh => (hh.ne hk).elim⟩

-- All possible original restrictions obtained by decoding d positions.
-- Choosing a proper continuation excludes one annotation per group.
def readBack (F : DNF n) (d : ℕ) (σ : R n) : Finset (R n) :=
  if d = 0 then {σ}
  else
    let T := first F σ
    (vars T).powerset.biUnion fun A =>
      if _h : 0 < A.card ∧ A.card ≤ d then
        (A.powerset.erase (yes T A)).biUnion fun B =>
          (readBack F (d-A.card) (fixBits σ A B)).image fun τ => clearBits τ A
      else ∅
termination_by d
decreasing_by omega

def factor (p : ℝ) (o : Option Bool) : ℝ := o.elim p (fun _ => (1-p)/2)
def mass (p : ℝ) (ρ : R n) : ℝ := ∏ i, factor p (ρ i)

lemma mass_nonneg {p : ℝ} (h : 0 ≤ p) (ht : p ≤ 1) (ρ : R n) : 0 ≤ mass p ρ := by
  apply Finset.prod_nonneg
  intro i _
  cases ρ i
  · exact h
  · exact div_nonneg (sub_nonneg.mpr ht) (by norm_num)

lemma mass_sum (n : ℕ) (p : ℝ) : (∑ ρ : R n, mass p ρ) = 1 := by
  have one : ∑ o : Option Bool, factor p o = 1 := by
    rw [Fintype.sum_option,Fintype.sum_bool]
    change p + ((1-p)/2 + (1-p)/2) = 1
    ring
  unfold mass
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Option Bool) (fun _ : Fin n => factor p)]
  simp [one]

lemma fix_weight (p : ℝ) (ρ : R n) (A B : Mask n) (h : ∀ i ∈ A, ρ i = none) :
    (2*p)^A.card * mass p (fixBits ρ A B) = (1-p)^A.card * mass p ρ := by
  unfold mass
  rw [← prod_mul_prod_compl A,← prod_mul_prod_compl A (fun i => factor p (ρ i))]
  have eq : (∏ i ∈ Aᶜ, factor p (fixBits ρ A B i)) = ∏ i ∈ Aᶜ, factor p (ρ i) := by
    apply prod_congr rfl
    intro i hi
    simp [fixBits,mem_compl.mp hi]
  have ep : (∏ i ∈ A, factor p (fixBits ρ A B i)) = ((1-p)/2)^A.card := by
    rw [← prod_const]
    exact prod_congr rfl (fun i hi => by simp [factor,fixBits,hi,Option.elim])
  have er : (∏ i ∈ A, factor p (ρ i)) = p^A.card := by
    rw [← prod_const]
    exact prod_congr rfl (fun i hi => by simp [h i hi,factor,Option.elim])
  rw [eq,ep,er,← mul_assoc,← mul_assoc,← mul_pow,← mul_pow]
  congr 2
  ring

lemma encoding (F : DNF n) (p : ℝ) (d : ℕ) (ρ : R n)
    (hd : 0 < d → ¬DTreeDepthLE n d (run F ρ)) :
    ∃ σ : R n, extR ρ σ ∧ ρ ∈ readBack F d σ ∧
      (1-p)^d * mass p ρ = (2*p)^d * mass p σ := by
  induction d using Nat.strong_induction_on generalizing ρ with
  | ind d ih =>
    by_cases h0 : d = 0
    · subst d
      exact ⟨ρ,fun _ _ e => e, by rw [readBack]; simp, by simp⟩
    have pos := Nat.pos_of_ne_zero h0
    let T := first F ρ
    obtain ⟨mt,hl,hn⟩ := find_live (hd pos)
    obtain ⟨A,B,sub,hk,le,alt,next⟩ := choose_group mt hl hn pos (hd pos)
    have hv : A ⊆ vars T := sub.trans (filter_subset _ _)
    have star (i) (hi : i ∈ A) : ρ i = none := (mem_filter.mp (sub hi)).2
    let ρ' := fixBits ρ A B
    obtain ⟨τ,he,hm,hw⟩ := ih (d-A.card) (by omega) ρ' (fun e => (next (by omega)).2)
    let σ := fixBits τ A (yes T A)
    have old (i) (hi : i ∉ A) : σ i = τ i := by simp [σ,fixBits,hi]
    have new (i) (hi : i ∈ A) : τ i = some (decide (i ∈ B)) :=
      he i _ (by simp [ρ',fixBits,hi])
    have ext : extR ρ σ := by
      intro i b hi
      have e : i ∉ A := by intro h; have contra := (star i h).symm.trans hi; cases contra
      rw [old i e]
      exact he i b (by simp [ρ',fixBits,e,hi])
    have alive : live T σ := by
      intro i
      by_cases ha : i ∈ A
      · exact .inr (.inr (yes_fix T τ A hv i ha))
      rcases hl i with t|t|t
      · exact .inl t
      · by_cases fixed : T i = none
        · exact .inl fixed
        have notfull : ¬ A.card < d := by
          intro h
          apply ha
          rw [(next h).1]
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fixed⟩,t⟩
        have e : d-A.card = 0 := by omega
        have et : ρ' = τ := by
          change ρ' ∈ readBack F (d-A.card) τ at hm
          rw [e,readBack] at hm
          simpa using hm
        exact .inr (.inl (by rw [old i ha,← et]; simp [ρ',fixBits,ha,t]))
      · cases b : T i with
        | none => exact .inl rfl
        | some v => exact .inr (.inr (ext _ v (t.trans b)))
    have found : first F σ = T := stable ext alive
    have reverse : fixBits σ A B = τ := by
      funext i
      by_cases hi : i ∈ A
      · simp [fixBits,hi,new i hi]
      · simp [fixBits,hi,old i hi]
    have clear : clearBits ρ' A = ρ := by
      funext i
      by_cases hi : i ∈ A
      · simp [clearBits,hi,star i hi]
      · simp [clearBits,hi,ρ',fixBits]
    have same : mass p σ = mass p τ := by
      apply prod_congr rfl
      intro i _
      by_cases hi : i ∈ A
      · simp [σ,fixBits,hi,new i hi,factor,Option.elim]
      · rw [old i hi]
    refine ⟨σ,ext,?_,?_⟩
    · rw [readBack,ite_eq_right h0]
      dsimp only
      rw [found]
      apply mem_biUnion.mpr
      refine ⟨A,mem_powerset.mpr hv,?_⟩
      rw [dite_eq_left ⟨hk,le⟩]
      apply mem_biUnion.mpr
      refine ⟨B,alt,?_⟩
      rw [reverse]
      exact mem_image.mpr ⟨ρ',hm,clear⟩
    · have de : d = A.card + (d-A.card) := by omega
      have fix : (2*p)^A.card * mass p ρ' = (1-p)^A.card * mass p ρ :=
        fix_weight p ρ A B star
      calc
        _ = (1-p)^(d-A.card) * ((1-p)^A.card * mass p ρ) := by
          rw [← mul_assoc,← pow_add,Nat.sub_add_cancel le]
        _ = (2*p)^A.card * ((1-p)^(d-A.card) * mass p ρ') := by rw [← fix]; ring
        _ = _ := by rw [hw,same,← mul_assoc,← pow_add,← de]

lemma powdiff (x y : ℝ) (hx : 0 ≤ x) (hy : x ≤ y) (m : ℕ) :
    y^(m+1) - x^(m+1) ≤ ((m:ℝ)+1)*(y-x)*y^m := by
  have yn : 0 ≤ y := hx.trans hy
  induction m with
  | zero => simp
  | succ m ih =>
    have a : x^(m+1) ≤ y^(m+1) := pow_le_pow_left₀ hx hy _
    have b := mul_le_mul_of_nonneg_right a (sub_nonneg.mpr hy)
    have c := mul_le_mul_of_nonneg_right ih yn
    push_cast
    rw [pow_succ y (m+1),pow_succ x (m+1)]
    rw [pow_succ y m] at b c ⊢
    linarith

lemma expBound : Real.exp (4/5) ≤ 9/4 := by
  apply (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num : (0:ℝ) ≤ 9/4) (by norm_num : (5:ℕ) ≠ 0)).mp
  rw [← Real.exp_nat_mul,show (↑(5:ℕ) : ℝ)*(4/5) = (↑(4:ℕ) : ℝ)*1 by norm_num,Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 4).trans (by norm_num)

lemma scalar {z : ℝ} (hz : 0 ≤ z) (m : ℕ) (ha : (5*(m:ℝ)-1)*z ≤ 2) :
    (1+2*z)^m - (1+z)^m ≤ 1 := by
  cases m with
  | zero => simp
  | succ m =>
    cases m with
    | zero => norm_num at ha ⊢;linarith
    | succ m =>
      have h := powdiff (1+z) (1+2*z) (by linarith) (by linarith) (m+1)
      push_cast at ha h
      have t : ((m:ℝ)+1)* (2*z) ≤ 4/5 := by linarith
      have q : ((m:ℝ)+1+1)*z ≤ 4/9 := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hz]
      have a : (1+2*z)^(m+1) ≤ 9/4 := by
        calc
          _ ≤ Real.exp (2*z)^(m+1) := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (2*z)]) _
          _ ≤ Real.exp (4/5) := by rw [← Real.exp_nat_mul];exact Real.exp_le_exp.mpr (by push_cast;exact t)
          _ ≤ _ := expBound
      apply h.trans
      rw [show 1+2*z-(1+z)=z by ring]
      exact (mul_le_mul q a (by positivity) (by norm_num)).trans (by norm_num)

lemma capacity {α : Type} [DecidableEq α] (U : Finset α) {w : ℕ} (hw : U.card ≤ w)
    {z : ℝ} (hz : 0 ≤ z) (ha : (5*(w:ℝ)-1)*z ≤ 2) :
    ∑ A ∈ U.powerset, ((2:ℝ)^A.card-1)*z^A.card ≤ 1 := by
  have a (u : ℝ) : ∑ A ∈ U.powerset, u^A.card = (1+u)^U.card := by
    simpa using (prod_one_add (f := fun _ => u) U).symm
  simp_rw [sub_mul,one_mul,← mul_pow]
  rw [sum_sub_distrib,a,a]
  exact scalar hz U.card ((mul_le_mul_of_nonneg_right (by gcongr) hz).trans ha)

lemma first_width {F : DNF n} (hf : ∀ T ∈ F, (vars T).card ≤ w) (σ : R n) :
    (vars (first F σ)).card ≤ w := by
  suffices ∀ L : List (R n), (∀ T ∈ L, (vars T).card ≤ w) →
      (vars (pick σ L)).card ≤ w by
    exact this F.toList (by simpa)
  intro L
  induction L with
  | nil => simp [pick,vars]
  | cons T L ih =>
    intro h
    rw [pick]
    split
    · exact h T (by simp)
    · exact ih (fun U m => h U (by simp [m]))

lemma count {F : DNF n} (hf : ∀ T ∈ F, (vars T).card ≤ w)
    {z : ℝ} (hz : 0 ≤ z) (ha : (5*(w:ℝ)-1)*z ≤ 2) (d : ℕ) (σ : R n) :
    ((readBack F d σ).card : ℝ) * z^d ≤ 1 := by
  induction d using Nat.strong_induction_on generalizing σ with
  | ind d ih =>
    by_cases hd : d = 0
    · subst d; rw [readBack]; simp
    let T := first F σ
    let branches (A : Mask n) := A.powerset.erase (yes T A)
    let decoded (A B : Mask n) := (readBack F (d-A.card) (fixBits σ A B)).image fun τ => clearBits τ A
    let cells (A : Mask n) := if 0 < A.card ∧ A.card ≤ d then
      (branches A).biUnion (decoded A) else ∅
    have eq : readBack F d σ = (vars T).powerset.biUnion cells := by
      rw [readBack,ite_eq_right hd]
      apply Finset.biUnion_congr rfl
      intro A _
      by_cases h : 0 < A.card ∧ A.card ≤ d
      · simp only [cells,T,branches,decoded,dite_eq_left h,ite_eq_left h]
      · simp only [cells,dite_eq_right h,ite_eq_right h]
    rw [eq]
    refine le_trans ?_ (capacity _ (first_width hf σ) hz ha)
    have bi : (((vars T).powerset.biUnion cells).card : ℝ) ≤
        ∑ A ∈ (vars T).powerset, ((cells A).card : ℝ) := by exact_mod_cast card_biUnion_le
    refine (mul_le_mul_of_nonneg_right bi (pow_nonneg hz d)).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro A _
    have bc : ((branches A).card : ℝ) = (2:ℝ)^A.card-1 := by
      dsimp [branches]
      rw [card_erase_of_mem (mem_powerset.mpr (yes_sub _ _)),card_powerset,
        Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
      push_cast; rfl
    rw [← bc]
    by_cases h : 0 < A.card ∧ A.card ≤ d
    · have e : cells A = (branches A).biUnion (decoded A) := by simp only [cells,ite_eq_left h]
      rw [e]
      have bi' : (((branches A).biUnion (decoded A)).card : ℝ) ≤
          ∑ B ∈ branches A, ((decoded A B).card : ℝ) := by exact_mod_cast card_biUnion_le
      refine (mul_le_mul_of_nonneg_right bi' (pow_nonneg hz d)).trans ?_
      rw [Finset.sum_mul]
      conv_rhs => rw [← nsmul_eq_mul,← Finset.sum_const]
      apply Finset.sum_le_sum
      intro B _
      have a := ih (d-A.card) (by omega) (fixBits σ A B)
      have sub : ((decoded A B).card : ℝ) ≤
          ((readBack F (d-A.card) (fixBits σ A B)).card : ℝ) := by
        exact_mod_cast card_image_le
      have sub' := (mul_le_mul_of_nonneg_right sub (pow_nonneg hz _)).trans a
      have mul := mul_le_mul_of_nonneg_right sub' (pow_nonneg hz A.card)
      rwa [one_mul,mul_assoc,← pow_add,Nat.sub_add_cancel h.2] at mul
    · simp only [cells,ite_eq_right h,card_empty,Nat.cast_zero,zero_mul]
      positivity

lemma weighted {F : DNF n} (hf : ∀ T ∈ F, (vars T).card ≤ w)
    {z : ℝ} (hz : 0 ≤ z) (ha : (5*(w:ℝ)-1)*z ≤ 2)
    {p : ℝ} (hp : 0 ≤ p) (ht : p ≤ 1) (d : ℕ) :
    ((1-p)*z)^d * (∑ ρ : R n, if DTreeDepthLE n d (run F ρ) then 0 else mass p ρ)
      ≤ (2*p)^d := by
  let cost (σ ρ : R n) := if ρ ∈ readBack F d σ then (2*p)^d * mass p σ * z^d else 0
  have nn (σ ρ : R n) : 0 ≤ cost σ ρ := by
    have := mass_nonneg hp ht σ
    unfold cost; split <;> positivity
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ ρ, ∑ σ, cost σ ρ := by
      apply Finset.sum_le_sum
      intro ρ _
      split
      · rw [mul_zero]; exact Finset.sum_nonneg fun i _ => nn i ρ
      next h =>
        obtain ⟨σ,_,hm,hw⟩ := encoding F p d ρ (fun _ => h)
        refine le_trans ?_ (Finset.single_le_sum (f := fun s => cost s ρ)
          (fun i _ => nn i ρ) (mem_univ σ))
        unfold cost; rw [ite_eq_left hm,mul_pow,mul_right_comm,hw]
    _ ≤ ∑ σ : R n, (2*p)^d * mass p σ := by
      rw [sum_comm]
      apply Finset.sum_le_sum
      intro σ _
      unfold cost
      rw [← sum_filter]
      have eq : univ.filter (fun ρ => ρ ∈ readBack F d σ) = readBack F d σ := by ext; simp
      rw [eq,sum_const,nsmul_eq_mul,← mul_assoc,mul_comm _ ((2*p)^d * mass p σ),mul_assoc]
      exact mul_le_of_le_one_right (mul_nonneg (pow_nonneg (by positivity) _) (mass_nonneg hp ht σ))
        (count hf hz ha d σ)
    _ = _ := by rw [← Finset.mul_sum,mass_sum,mul_one]

theorem switch (n w t : ℕ) (p : ℝ) (hp : 0 ≤ p) (ht : p ≤ 1) (F : DNF n)
    (hf : ∀ T ∈ F, (vars T).card ≤ w) :
    (∑ ρ : R n, if DTreeDepthLE n t (run F ρ) then 0 else mass p ρ) ≤ (5*p*w)^t := by
  by_cases h0 : w = 0
  · have always (ρ : R n) : DTreeDepthLE n t (run F ρ) := by
      by_contra no
      obtain ⟨hm,_,ha⟩ := find_live no
      have h := hf _ hm
      have l := card_le_card (show active (first F ρ) ρ ⊆ vars (first F ρ) from filter_subset _ _)
      have := card_pos.mpr ha
      omega
    simp only [always,ite_true,sum_const_zero]
    positivity
  by_cases large : 1 ≤ 5*p*(w:ℝ)
  · refine le_trans ?_ (one_le_pow₀ (n:=t) large)
    calc
      _ ≤ ∑ ρ : R n, mass p ρ := by
        apply Finset.sum_le_sum
        intro ρ _
        split
        · exact mass_nonneg hp ht ρ
        · exact le_rfl
      _ = 1 := mass_sum n p
  have wh : (1 : ℝ) ≤ w := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
  have ph : 0 < 1-p := by nlinarith
  let z : ℝ := 2/(5*(w:ℝ)-1)
  have den : 0 < (5*(w:ℝ)-1) := by linarith
  have zp : 0 < z := div_pos (by norm_num) den
  have ze : (5*(w:ℝ)-1)*z = 2 := mul_div_cancel₀ _ den.ne'
  apply le_of_mul_le_mul_left _ (pow_pos (mul_pos ph zp) t)
  refine (weighted hf zp.le ze.le hp ht t).trans ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have h : 1 ≤ (1-p)*z*(5*(w:ℝ))/2 := by
    nlinarith [mul_nonneg zp.le (sub_nonneg.mpr (le_of_not_ge large))]
  convert mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hp) using 1 <;> ring

end
end SwitchFive


theorem OG.Se033d2d1bfcc4acbf2feb63fa44bfbe9 :
    open Classical in
∀ (n w t : ℕ) (p : ℝ), 0 ≤ p → p ≤ 1 → ∀ F : Finset (Fin n → Option Bool), (∀ T ∈ F, (Finset.univ.filter (fun i => T i ≠ none)).card ≤ w) → ∑ ρ : Fin n → Option Bool, (if PEqualNP.Library.DecisionTreeDepthAtMost n (fun x => decide (∃ T ∈ F, ∀ i, T i = none ∨ T i = some ((ρ i).getD (x i)))) t then 0 else ∏ i, (ρ i).elim p (fun _ => (1 - p) / 2)) ≤ (5 * p * w) ^ t := by
  intro n w t p hp ht F hw
  exact SwitchFive.switch n w t p hp ht F hw
