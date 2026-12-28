import Mathlib
import PEqualNP.Defs.BooleanMeasuresDecisionTree

-- A prefix encoding for the switching lemma. Formalized with Codex.
namespace RestrictionCode
open PEqualNP.Library Finset
noncomputable section
open scoped Classical
abbrev Term (n : ℕ) := List (Fin n × Bool)
abbrev DNF (n : ℕ) := List (Term n)
abbrev Rst (n : ℕ) := Fin n → Option Bool
abbrev Code (w d : ℕ) := Fin d → (Fin w × Bool × Bool)
variable {n w d : ℕ}

def value (ρ : Rst n) (x : Fin n → Bool) (i : Fin n) := (ρ i).getD (x i)
def run (F : DNF n) (ρ : Rst n) (x : Fin n → Bool) : Bool :=
  F.any fun T => T.all fun l => value ρ x l.1 == l.2
def live (T : Term n) (ρ : Rst n) : Prop :=
  ∃ x, ∀ l ∈ T, value ρ x l.1 = l.2
def star (T : Term n) (ρ : Rst n) : Prop :=
  ∃ l ∈ T, ρ l.1 = none
def consistent (T : Term n) : Prop :=
  ∀ l ∈ T, ∀ r ∈ T, l.1 = r.1 → l.2 = r.2
def first (ρ : Rst n) : DNF n → Term n
  | [] => []
  | T :: F => if live T ρ then T else first ρ F
def extR (ρ σ : Rst n) : Prop := ∀ i b, ρ i = some b → σ i = some b
def safe (ρ σ : Rst n) (T : Term n) : Prop :=
  ∀ l ∈ T, ρ l.1 = none → σ l.1 = none ∨ σ l.1 = some l.2
def bad (F : DNF n) (ρ : Rst n) : ℕ → Prop
  | 0 => True
  | d+1 => ¬ DTreeDepthLE n d (run F ρ)

lemma live_cons {T : Term n} {ρ : Rst n} (h : live T ρ) : consistent T := by
  obtain ⟨x,h⟩ := h
  intro l hl r hr e
  exact (h l hl).symm.trans ((congrArg (value ρ x) e).trans (h r hr))

lemma live_down {T : Term n} {ρ σ : Rst n} (he : extR ρ σ) (h : live T σ) :
    live T ρ := by
  obtain ⟨x,hx⟩ := h
  refine ⟨value σ x,fun l hl => ?_⟩
  rw [← hx l hl]
  unfold value
  cases h : ρ l.1 with
  | none => rfl
  | some b => simp [he l.1 b h]

lemma live_up {T : Term n} {ρ σ : Rst n} (he : extR ρ σ) (hs : safe ρ σ T)
    (h : live T ρ) : live T σ := by
  obtain ⟨x,hx⟩ := h
  refine ⟨x,fun l hl => ?_⟩
  specialize hx l hl
  unfold value at *
  cases e : ρ l.1 with
  | none =>
    rcases hs l hl e with a|a
    · simpa [a,e] using hx
    · simp [a]
  | some b => simpa [he _ _ e,e] using hx

lemma first_stable (F : DNF n) {ρ σ : Rst n} (he : extR ρ σ)
    (hs : safe ρ σ (first ρ F)) : first σ F = first ρ F := by
  induction F with
  | nil => rfl
  | cons T F ih =>
    by_cases h : live T ρ
    · simp only [first, h, ite_true] at hs
      simp [first,h,live_up he hs h]
    · have h' : ¬live T σ := fun a => h (live_down he a)
      simp only [first,h,h',ite_false] at *
      exact ih hs

lemma first_live (F : DNF n) {ρ : Rst n} (h : ∃ T ∈ F, live T ρ) :
    first ρ F ∈ F ∧ live (first ρ F) ρ := by
  induction F with
  | nil => simp at h
  | cons T F ih =>
    by_cases a : live T ρ
    · simp [first,a]
    obtain ⟨U,hU,hl⟩ := h
    rcases List.mem_cons.mp hU with rfl|hU
    · exact (a hl).elim
    obtain ⟨m,v⟩ := ih ⟨U,hU,hl⟩
    simp [first,a,m,v]

lemma constant_le {f : (Fin n → Bool) → Bool} (b : Bool) (hb : ∀ x, f x = b)
    (d : ℕ) : DTreeDepthLE n d f := by
  induction d with
  | zero => exact ⟨b,hb⟩
  | succ d ih => rw [DTreeDepthLE]; exact .inl ih

lemma find_live {F : DNF n} {ρ : Rst n} (h : bad F ρ (d+1)) :
    first ρ F ∈ F ∧ consistent (first ρ F) ∧ star (first ρ F) ρ := by
  have ev (x) : run F ρ x = true ↔ ∃ T ∈ F, ∀ l ∈ T, value ρ x l.1 = l.2 := by
    simp [run,List.any_eq_true,List.all_eq_true]
  have someT : ∃ T ∈ F, live T ρ := by
    by_contra hn
    apply h
    apply constant_le false
    intro x
    by_contra ne
    obtain ⟨T,hm,hx⟩ := (ev x).mp (by cases e : run F ρ x <;> simp_all)
    exact hn ⟨T,hm,x,hx⟩
  obtain ⟨hm,ht⟩ := first_live F someT
  refine ⟨hm,live_cons ht,?_⟩
  by_contra hn
  obtain ⟨x,hx⟩ := ht
  apply h
  apply constant_le true
  intro y
  apply (ev y).mpr
  refine ⟨first ρ F, hm,fun l hl => ?_⟩
  rw [← hx l hl]
  unfold value
  cases e : ρ l.1 with
  | none => exact (hn ⟨l,hl,e⟩).elim
  | some => rfl

lemma branch {F : DNF n} {ρ : Rst n} (h : bad F ρ (d+1))
    {i : Fin n} (hi : ρ i = none) :
    ∃ b, bad F (Function.update ρ i (some b)) d := by
  cases d with
  | zero => exact ⟨false,True.intro⟩
  | succ d =>
    by_contra! he
    apply h
    rw [DTreeDepthLE]
    refine .inr ⟨i,fun b => ?_⟩
    have eq : (fun x => run F ρ (Function.update x i b)) =
        run F (Function.update ρ i (some b)) := by
      funext x
      have ve : value ρ (Function.update x i b) = value (Function.update ρ i (some b)) x := by
        funext a
        by_cases c : a = i
        · subst a; simp [value,hi]
        · simp [value,c]
      simp only [run,ve]
    rw [eq]
    exact not_not.mp (he b)

def factor (p : ℚ) (o : Option Bool) : ℚ := Option.elim o p (fun _ => (1-p)/2)
def mass (p : ℚ) (ρ : Rst n) : ℚ := ∏ i, factor p (ρ i)
lemma mass_nonneg {p : ℚ} (h : 0 ≤ p) (ht : p ≤ 1) (ρ : Rst n) : 0 ≤ mass p ρ := by
  apply Finset.prod_nonneg
  intro i _
  cases ρ i
  · exact h
  · exact div_nonneg (sub_nonneg.mpr ht) (by norm_num)
lemma mass_sum (n : ℕ) (p : ℚ) : (∑ ρ : Rst n, mass p ρ) = 1 := by
  have one : ∑ o : Option Bool, factor p o = 1 := by
    rw [Fintype.sum_option,Fintype.sum_bool]
    change p + ((1-p)/2 + (1-p)/2) = 1
    ring
  unfold mass
  have pr := Fintype.prod_sum (κ := fun _ : Fin n => Option Bool)
    (fun _ : Fin n => factor p)
  rw [← pr]
  simp [one]

lemma mass_update (p : ℚ) (ρ : Rst n) (i : Fin n) (b : Bool) (h : ρ i = none) :
    (2*p) * mass p (Function.update ρ i (some b)) = (1-p) * mass p ρ := by
  let r := Function.update ρ i (some b)
  have hr : (∏ j ∈ univ.erase i, factor p (r j)) = ∏ j ∈ univ.erase i, factor p (ρ j) := by
    apply prod_congr rfl
    intro j hj
    rw [show r j = ρ j from Function.update_of_ne (mem_erase.mp hj).1 _ _]
  change (2*p) * mass p r = _
  unfold mass
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => factor p (ρ j)) (mem_univ i),hr,h]
  simp [r, factor, Option.elim]
  ring

def current (F : DNF n) (a : Option (Term n)) (ρ : Rst n) := a.getD (first ρ F)
def ok (F : DNF n) (a : Option (Term n)) (ρ : Rst n) :=
  ∀ T, a = some T → T ∈ F ∧ consistent T ∧ star T ρ

-- Restore the original restriction from the short annotation and the
-- completed restriction. Each annotation records the position, answer,
-- and whether the current term continues.
def decode (F : DNF n) : (d : ℕ) → Option (Term n) → Code w d → Rst n → Rst n
  | 0, _, _, σ => σ
  | d+1, a, c, σ =>
    let T := current F a σ
    let (idx,b,more) := c 0
    match T[idx.val]? with
    | none => σ
    | some l =>
      Function.update (decode F d (if more then some T else none) (Fin.tail c)
        (Function.update σ l.1 (some b))) l.1 none

lemma encode (p : ℚ) {F : DNF n} (hw : ∀ T ∈ F, T.length ≤ w)
    (d : ℕ) (a : Option (Term n)) (ρ : Rst n) (ha : ok F a ρ) (hb : bad F ρ d) :
    ∃ (σ : Rst n) (c : Code w d), extR ρ σ ∧ safe ρ σ (current F a ρ) ∧
      (2*p)^d * mass p σ = (1-p)^d * mass p ρ ∧ decode F d a c σ = ρ := by
  induction d generalizing a ρ with
  | zero =>
    refine ⟨ρ,Fin.elim0,fun _ _ h => h,fun _ _ h => .inl h,?_,rfl⟩
    simp
  | succ d ih =>
    let T := current F a ρ
    have start : T ∈ F ∧ consistent T ∧ star T ρ := by
      unfold T current
      cases a with
      | none => exact find_live hb
      | some U => exact ha U rfl
    obtain ⟨mt,co,l,ml,ho⟩ := start
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp ml
    let idx : Fin w := ⟨j.val,lt_of_lt_of_le j.isLt (hw T mt)⟩
    have read : T[idx.val]? = some l := List.getElem?_eq_some_iff.mpr ⟨j.isLt,hj⟩
    obtain ⟨b,hb'⟩ := branch hb ho
    let ρ' := Function.update ρ l.1 (some b)
    let more := decide (star T ρ')
    let a' := if more then some T else none
    have ha' : ok F a' ρ' := by
      intro U e
      by_cases x : star T ρ'
      · simp [a',more,x] at e
        subst U
        exact ⟨mt,co,x⟩
      · simp [a',more,x] at e
    obtain ⟨τ,c,he,hs,hp,hd⟩ := ih a' ρ' ha' hb'
    let σ := Function.update τ l.1 (some l.2)
    have he' : extR ρ σ := by
      intro i r h
      have ne : i ≠ l.1 := by rintro rfl; simp_all
      rw [show σ i = τ i from Function.update_of_ne ne _ _]
      exact he i r (by simp [ρ',ne,h])
    have hs' : safe ρ σ T := by
      intro u hu e
      by_cases eq : u.1 = l.1
      · right
        simp [σ,eq,co u hu l ml eq]
      · have eq' : ρ' u.1 = none := by simp [ρ',eq,e]
        have x : star T ρ' := ⟨u,hu,eq'⟩
        have aa : current F a' ρ' = T := by simp [current,a',more,x]
        rw [aa] at hs
        simpa [σ,eq] using hs u hu eq'
    have same : current F a σ = T := by
      unfold T current at *
      cases a with
      | none => exact first_stable F he' hs'
      | some => rfl
    have fixed : τ l.1 = some b := he _ _ (by simp [ρ'])
    have undo : Function.update σ l.1 (some b) = τ := by
      rw [show σ = Function.update τ l.1 (some l.2) from rfl, Function.update_idem,
        ← fixed,Function.update_eq_self]
    refine ⟨σ, Fin.cons (idx,b,more) c,he',hs',?_,?_⟩
    · have hm : mass p σ = mass p τ := by
        apply prod_congr rfl
        intro i _
        by_cases e : i = l.1
        · subst i; simp [σ,fixed,factor,Option.elim]
        · simp [σ,e]
      rw [pow_succ,pow_succ,hm]
      calc
        _ = (2*p) * ((2*p)^d * mass p τ) := by ring
        _ = (1-p)^d * ((2*p) * mass p ρ') := by rw [hp]; ring
        _ = _ := by rw [show (2*p) * mass p ρ' = _ from mass_update p ρ l.1 b ho]; ring
    · rw [decode]
      simp only [same,Fin.cons_zero,read,Fin.tail_cons,undo]
      change Function.update (decode F d a' c τ) l.1 none = _
      rw [hd]
      unfold ρ'
      rw [Function.update_idem]
      exact congrArg (Function.update ρ l.1) ho.symm |>.trans (Function.update_eq_self _ _)

lemma total_bound {p : ℚ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (F : DNF n)
    (hw : ∀ T ∈ F, T.length ≤ w) (d : ℕ) :
    (1-p)^d * (∑ ρ ∈ univ.filter (fun ρ => bad F ρ d), mass p ρ)
      ≤ (8*p*w)^d := by
  classical
  let S : Finset (Rst n) := univ.filter (fun ρ => bad F ρ d)
  let Z := Rst n × Code w d
  have henc (r : ↥S) : ∃ z : Z, (2*p)^d * mass p z.1 = (1-p)^d * mass p r.val ∧
      decode F d none z.2 z.1 = r.val := by
    obtain ⟨σ,c,_,_,a,b⟩ := encode p hw d none r.val (by simp [ok]) (mem_filter.mp r.property).2
    exact ⟨(σ,c),a,b⟩
  choose f hf hd using henc
  have hinj : Function.Injective f := by
    intro a b eq
    apply Subtype.ext
    rw [← hd a,← hd b,eq]
  let μ : Z → ℚ := fun z => (2*p)^d * mass p z.1
  have four : (Fintype.card (Code w d) : ℚ) = (4*(w : ℚ))^d := by
    simp [Code]
    ring
  calc
    _ = ∑ r ∈ S.attach, μ (f r) := by
      simp only [μ,hf]
      rw [← Finset.mul_sum,Finset.sum_attach]
    _ = ∑ z ∈ S.attach.image f, μ z := (sum_image hinj.injOn).symm
    _ ≤ ∑ z : Z, μ z := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      exact fun z _ _ => mul_nonneg (pow_nonneg (by positivity) d) (mass_nonneg hp hp1 z.1)
    _ = (8*p*w)^d := by
      dsimp [μ,Z]
      rw [Fintype.sum_prod_type]
      simp only [sum_const,card_univ,nsmul_eq_mul,four,← Finset.mul_sum,mass_sum]
      rw [mul_one,← mul_pow]
      ring

theorem bound (F : DNF n) (s : ℕ) (p : ℚ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hw : ∀ T ∈ F, T.length ≤ w) :
    (∑ ρ ∈ univ.filter (fun ρ => bad F ρ (s+1)), mass p ρ) ≤ (10*p*w)^(s+1) := by
  classical
  by_cases hz : w = 0
  · have hem : univ.filter (fun ρ => bad F ρ (s+1)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro ρ h
      obtain ⟨hm,_,l,hl,_⟩ := find_live (mem_filter.mp h).2
      have em : first ρ F = [] := List.length_eq_zero_iff.mp (by have := hw _ hm; omega)
      simp [em] at hl
    rw [hem,sum_empty]
    positivity
  by_cases large : 1 ≤ 10*p*(w:ℚ)
  · exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun ρ _ _ => mass_nonneg hp hp1 ρ)) (by rw [mass_sum]; exact one_le_pow₀ large)
  have hw1 : (1 : ℚ) ≤ w := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  have small : p < 1/10 := by
    have h := mul_le_mul_of_nonneg_left hw1 (show 0 ≤ (10:ℚ)*p by positivity)
    linarith
  apply le_of_mul_le_mul_left _ (pow_pos (show 0 < 1-p by linarith) (s+1))
  refine (total_bound hp hp1 F hw (s+1)).trans ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ = 8*(p*w) := by ring
    _ ≤ ((1-p)*10)*(p*w) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

end
end RestrictionCode


theorem OG.S4628db3ae4ce64b87595261ba4237b01 :
    ∀ (n w s : ℕ) (p : ℚ) (F : List (List (Fin n × Bool))), 0 ≤ p → p ≤ 1 → (∀ T ∈ F, T.length ≤ w) → (∑ ρ ∈ @Finset.filter (Fin n → Option Bool) (fun ρ => ¬ PEqualNP.Library.DTreeDepthLE n s (fun x => F.any (fun T => T.all (fun l => (ρ l.1).getD (x l.1) == l.2)))) (Classical.decPred _) Finset.univ, ∏ i, Option.elim (ρ i) p (fun _ => (1 - p) / 2)) ≤ (10 * p * w) ^ (s + 1) := by
  intro n w s p F hp hp1 hw
  exact RestrictionCode.bound F s p hp hp1 hw
