import Mathlib
-- Local sharp bound for the polynomial pigeonhole certificate, with Codex.
namespace PHP

open MvPolynomial Finset
noncomputable section
abbrev Pair (n : ℕ) := Fin (n+1) × Fin n
abbrev Poly (K : Type) [CommRing K] (n : ℕ) := MvPolynomial (Pair n) K
variable {n : ℕ} {K : Type} [CommRing K]

/-- A monomial is consistent when its support is a partial matching. -/
def Good (S : Finset (Pair n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x.1 = y.1 ∨ x.2 = y.2 → x = y

open scoped Classical in
def weight (K : Type) [CommRing K] (S : Finset (Pair n)) : K :=
  if Good S then (Nat.factorial (n - S.card) : K) else 0

def L : Poly K n →+ K :=
  (Finsupp.linearCombination K (fun s : Pair n →₀ ℕ => weight K s.support)).toAddMonoidHom.comp
    { toFun := fun p => AddMonoidAlgebra.coeff p
      map_add' := by intros; rfl
      map_zero' := rfl }

lemma evalMono (s : Pair n →₀ ℕ) (q : K) :
    L (monomial s q) = q * weight K s.support := by
  change Finsupp.linearCombination K (fun s : Pair n →₀ ℕ => weight K s.support)
    (Finsupp.single s q) = _
  simp

lemma evalVar (s : Pair n →₀ ℕ) (q : K) (e : Pair n) :
    L (monomial s q * X e) = q * weight K (insert e s.support) := by
  rw [X, monomial_mul_monomial, evalMono, mul_one, Finsupp.support_add_eq_union,
    Finsupp.support_single _ one_ne_zero, union_comm, singleton_union]

lemma evalTwo (s : Pair n →₀ ℕ) (q : K) (e f : Pair n) :
    L (monomial s q * (X e * X f)) =
      q * weight K (insert f (insert e s.support)) := by
  rw [← mul_assoc, X, monomial_mul_monomial, evalVar, mul_one, Finsupp.support_add_eq_union,
    Finsupp.support_single _ one_ne_zero, union_comm s.support, singleton_union]

lemma bad_weight {S : Finset (Pair n)} (h : ¬Good S) : weight K S = 0 := by
  unfold weight
  rw [ite_eq_right h]

lemma fresh {S : Finset (Pair n)} (g : Good S) (i : Fin (n+1)) (j : Fin n)
    (hi : ¬∃ y, (i,y) ∈ S) (hj : j ∉ S.image Prod.snd) :
    Good (insert (i,j) S) := by
  intro x hx y hy eq
  rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
  · rfl
  · exfalso
    rcases eq with h|h
    · exact hi ⟨y.2, by rw [show i = y.1 from h]; exact hy⟩
    · exact hj (mem_image.mpr ⟨y,hy,h.symm⟩)
  · exfalso
    rcases eq with h|h
    · exact hi ⟨x.2, by rw [show i = x.1 from h.symm]; exact hx⟩
    · exact hj (mem_image.mpr ⟨x,hx,h⟩)
  · exact g x hx y hy eq

lemma extend (S : Finset (Pair n)) (i : Fin (n+1)) (hs : S.card < n) :
    ∑ j : Fin n, weight K (insert (i,j) S) = weight K S := by
  classical
  by_cases g : Good S
  · by_cases used : ∃ y, (i,y) ∈ S
    · obtain ⟨y,hy⟩ := used
      rw [sum_eq_single_of_mem y (mem_univ y),insert_eq_of_mem hy]
      intro z _ hz
      apply bad_weight
      intro conflict
      exact hz (congrArg Prod.snd (conflict (i,z) (by simp) (i,y)
        (mem_insert_of_mem hy) (.inl rfl)))
    · let T := S.image Prod.snd
      have ct : T.card = S.card :=
        card_image_of_injOn fun x hx y hy e => g x hx y hy (.inr e)
      have ev (j : Fin n) : weight K (insert (i,j) S) =
          if j ∉ T then (Nat.factorial (n - (S.card+1)) : K) else 0 := by
        split
        next h =>
          have ne : (i,j) ∉ S := fun a => used ⟨j,a⟩
          rw [weight, ite_eq_left (fresh g i j used h),card_insert_of_notMem ne]
        next h =>
          apply bad_weight
          obtain ⟨x,hx,rfl⟩ := mem_image.mp (not_not.mp h : j ∈ S.image Prod.snd)
          intro gg
          have e := gg (i,x.2) (by simp) x (mem_insert_of_mem hx) (.inr rfl)
          exact used ⟨x.2, e.symm ▸ hx⟩
      simp_rw [ev]
      rw [← Finset.sum_filter, ← Finset.compl_filter (fun j => j ∈ T),
          show (univ.filter (fun j => j ∈ T)) = T by ext; simp,
          sum_const,card_compl,Fintype.card_fin,ct,nsmul_eq_mul,weight,ite_eq_left g]
      have he : n - S.card = n - (S.card+1) + 1 := by omega
      nth_rw 2 [he]
      rw [Nat.factorial_succ, ← he, Nat.cast_mul]
  · rw [bad_weight g]
    apply sum_eq_zero
    intro j _
    apply bad_weight
    intro g'
    exact g (fun x hx y hy => g' x (mem_insert_of_mem hx) y (mem_insert_of_mem hy))

lemma row (i : Fin (n+1)) (a : Poly K n) (hn : 1 ≤ n) (ha : a.totalDegree ≤ n-1) :
    L (a * ((∑ j : Fin n, X (i,j)) - 1)) = 0 := by
  rw [a.as_sum, Finset.sum_mul, map_sum]
  apply Finset.sum_eq_zero
  intro s hs
  have ht : s.support.card < n := by
    have h1 : s.support.card ≤ s.sum (fun _ r => r) := by
      change s.support.card ≤ ∑ t ∈ s.support, s t
      calc
        _ = ∑ _t ∈ s.support, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun t h => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h)
    exact lt_of_le_of_lt (h1.trans (MvPolynomial.le_totalDegree hs)) (by omega)
  rw [mul_sub, mul_one, Finset.mul_sum, map_sub, map_sum, evalMono]
  simp_rw [evalVar]
  rw [← Finset.mul_sum, extend _ i ht, sub_self]

lemma collision (i k : Fin (n+1)) (j : Fin n) (h : i < k) (b : Poly K n) :
    L (b * (X (i,j) * X (k,j))) = 0 := by
  rw [b.as_sum, Finset.sum_mul, map_sum]
  apply Finset.sum_eq_zero
  intro s _
  rw [evalTwo,bad_weight,mul_zero]
  intro g
  exact h.ne (congrArg Prod.fst (g (i,j) (by simp) (k,j) (by simp) (.inr rfl)))

lemma boolEq (v : Pair n) (q : Poly K n) :
    L (q * (X v ^ 2 - X v)) = 0 := by
  rw [q.as_sum, Finset.sum_mul, map_sum]
  apply Finset.sum_eq_zero
  intro s _
  rw [mul_sub, map_sub, pow_two, evalTwo, evalVar, insert_idem, sub_self]

lemma nonzero (n : ℕ) (hfac : (Nat.factorial n : K) ≠ 0) : L (1 : Poly K n) ≠ 0 := by
  have emp : Good (∅ : Finset (Pair n)) := by simp [Good]
  rw [← map_one (C : K →+* Poly K n), C_apply, evalMono, Finsupp.support_zero, weight,
    ite_eq_left emp, card_empty, Nat.sub_zero, one_mul]
  exact hfac

end
end PHP

namespace PHP
open MvPolynomial Finset
noncomputable section
abbrev I (n : ℕ) := Fin (n+1)
abbrev J (n : ℕ) := Fin n
variable {n : ℕ} {K : Type} [CommRing K]
def rowsum (K : Type) [CommRing K] (i : I n) : Poly K n := ∑ j : J n, X (i,j)
abbrev Coef (K : Type) [CommRing K] (n : ℕ) := J n → I n → I n → Poly K n
def pairs (b : Coef K n) : Poly K n :=
  ∑ j, ∑ i, ∑ k, if i < k then b j i k * (X (i,j) * X (k,j)) else 0

variable [Nontrivial K]

omit [Nontrivial K] in
lemma boundProd {ι : Type} (s : Finset ι) (f : ι → Poly K n)
    (h : ∀ i, (f i).totalDegree ≤ 1) : (∏ i ∈ s, f i).totalDegree ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha,card_insert_of_notMem ha]
    exact (totalDegree_mul ..).trans ((Nat.add_le_add (h a) ih).trans (Nat.add_comm 1 s.card).le)

lemma telescope (s : Finset (I n)) :
    ∃ a : I n → Poly K n, (∀ i, (a i).totalDegree ≤ s.card-1) ∧
      ∑ i, a i * (rowsum K i - 1) = 1 - ∏ i ∈ s, rowsum K i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a,ha,he⟩ := ih
    let t := ∏ j ∈ s, rowsum K j
    have ht : t.totalDegree ≤ s.card := by
      apply boundProd
      intro j
      apply totalDegree_finsetSum_le
      intro k _
      exact (totalDegree_X _).le
    refine ⟨fun k => a k + (if i = k then -t else 0),?_,?_⟩
    · rw [card_insert_of_notMem hi]
      intro k
      apply (totalDegree_add ..).trans
      refine max_le ((ha k).trans (by omega)) ?_
      split
      · rw [totalDegree_neg]; omega
      · simp
    · simp only [add_mul, Finset.sum_add_distrib, he, ite_mul, zero_mul,
        Fintype.sum_ite_eq i, prod_insert hi]
      dsimp [t]
      ring

lemma certified (f : I n → J n) :
    ∃ b : Coef K n, (∀ j i k, (b j i k).totalDegree ≤ n - 1) ∧
      pairs b = ∏ i, X (i, f i) := by
  classical
  obtain ⟨i,k,h,e⟩ : ∃ i k, i < k ∧ f i = f k := by
    obtain ⟨u,v,h,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [I,J])
    rcases lt_or_gt_of_ne h with l|l
    · exact ⟨u,v,l,e⟩
    · exact ⟨v,u,l,e.symm⟩
  let S := ((univ : Finset (I n)).erase i).erase k
  have hk : k ∈ (univ : Finset (I n)).erase i := by simp [h.ne.symm]
  let t : Poly K n := ∏ r ∈ S, X (r,f r)
  have ht : t.totalDegree ≤ n-1 := by
    have hc : S.card = n-1 := by
      simp only [S,card_erase_of_mem hk,card_erase_of_mem (mem_univ i),card_univ,
        I,Fintype.card_fin,Nat.add_sub_cancel]
    rw [← hc]
    exact boundProd _ _ (fun r => (totalDegree_X _).le)
  refine ⟨fun j a d => if j = f i ∧ a = i ∧ d = k then t else 0,?_,?_⟩
  · intro j a d
    dsimp only
    split
    · exact ht
    · simp
  · unfold pairs
    rw [sum_eq_single_of_mem (f i) (mem_univ _)]
    · rw [sum_eq_single_of_mem i (mem_univ _)]
      · rw [sum_eq_single_of_mem k (mem_univ _)]
        · simp only [h,ite_true,true_and]
          have hp := prod_erase_mul (univ : Finset (I n)) (fun r => (X (r,f r) : Poly K n)) (mem_univ i)
          have hq := prod_erase_mul ((univ : Finset (I n)).erase i) (fun r => (X (r,f r) : Poly K n)) hk
          change t * X (k,f k) = _ at hq
          rw [← hp, ← hq, e]
          ring
        · intro d _ hd
          simp [hd]
      · intro a _ ha
        simp [ha]
    · intro j _ hj
      simp [hj]

lemma upper (n : ℕ) :
    ∃ (a : I n → Poly K n) (b : Coef K n),
      (∀ i, (a i).totalDegree ≤ n) ∧ (∀ j i k, (b j i k).totalDegree ≤ n-1) ∧
      (∑ i, a i * (rowsum K i - 1)) + pairs b = 1 := by
  classical
  obtain ⟨a,ha,he⟩ := telescope (K := K) (univ : Finset (I n))
  choose b hb eb using (certified (K := K) (n := n))
  refine ⟨a,fun j i k => ∑ f, b f j i k,by simpa [I] using ha,?_,?_⟩
  · exact fun j i k => totalDegree_finsetSum_le (fun f _ => hb f j i k)
  rw [he]
  suffices h : pairs (fun j i k => ∑ f, b f j i k) = ∏ i, rowsum K i by rw [h,sub_add_cancel]
  unfold rowsum
  rw [Fintype.prod_sum]
  simp_rw [← eb]
  unfold pairs
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : i < k <;> simp [h,Finset.sum_mul]

omit [Nontrivial K] in
lemma lower (n : ℕ) (hn : 1 ≤ n) (hfac : (Nat.factorial n : K) ≠ 0) (a : I n → Poly K n) (b : Coef K n) (q : Pair n → Poly K n)
    (h : (∑ i, a i * (rowsum K i - 1)) + pairs b +
       ∑ v, q v * (X v ^ 2 - X v) = 1) :
    ∃ i, n ≤ (a i).totalDegree := by
  by_contra! hsmall
  apply nonzero n hfac
  rw [← h,map_add,map_add]
  have rows : L (∑ i, a i * (rowsum K i - 1)) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero (fun i _ => row i (a i) hn (Nat.le_sub_one_of_lt (hsmall i)))
  have coll : L (pairs b) = 0 := by
    unfold pairs
    simp only [map_sum]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_
    split
    · exact collision _ _ _ (by assumption) _
    · exact map_zero _
  rw [rows,coll,zero_add,zero_add,map_sum]
  exact Finset.sum_eq_zero (fun v _ => boolEq v (q v))

/-- Existence of a certificate with all multipliers of total degree at
most d. The row constraints alone force the optimal lower bound. -/
def certificate (K : Type) [CommRing K] (n d : ℕ) : Prop :=
  ∃ (a : I n → Poly K n) (b : Coef K n) (q : Pair n → Poly K n),
    (∀ i, (a i).totalDegree ≤ d) ∧ (∀ j i k, (b j i k).totalDegree ≤ d) ∧
    (∀ v, (q v).totalDegree ≤ d) ∧
    (∑ i, a i * (rowsum K i - 1)) + pairs b + ∑ v, q v * (X v ^ 2 - X v) = 1

omit [Nontrivial K] in
theorem threshold (n d : ℕ) (hfac : (Nat.factorial n : K) ≠ 0) :
    certificate K n d ↔ n ≤ d := by
  have _inst : Nontrivial K := ⟨⟨_,_, hfac⟩⟩
  constructor
  · rintro ⟨a,b,q,ha,_,_,h⟩
    by_cases hn : 1 ≤ n
    · obtain ⟨i,hi⟩ := lower n hn hfac a b q h
      exact hi.trans (ha i)
    · omega
  · intro hd
    obtain ⟨a,b,ha,hb,h⟩ := upper (K := K) n
    exact ⟨a,b,fun _ => 0,fun i => (ha i).trans hd,
      fun j i k => (hb j i k).trans (by omega), by simp, by simpa using h⟩

theorem rational_threshold (n d : ℕ) : certificate ℚ n d ↔ n ≤ d := by
  apply threshold
  exact_mod_cast Nat.factorial_ne_zero n
end
end PHP
#print axioms PHP.lower
#print axioms PHP.upper
#print axioms PHP.threshold
#print axioms PHP.rational_threshold
