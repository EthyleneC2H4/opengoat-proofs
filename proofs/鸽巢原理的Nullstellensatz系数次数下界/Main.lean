import Mathlib

-- Formalized with Codex assistance.
namespace PHP

open MvPolynomial Finset
noncomputable section
abbrev Pair (n : ℕ) := Fin (n+1) × Fin n
abbrev Poly (n : ℕ) := MvPolynomial (Pair n) ℚ
variable {n : ℕ}

/-- A monomial is consistent when its support is a partial matching. -/
def Good (S : Finset (Pair n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x.1 = y.1 ∨ x.2 = y.2 → x = y

open scoped Classical in
def weight (S : Finset (Pair n)) : ℚ :=
  if Good S then (Nat.factorial (n - S.card) : ℚ) else 0

def L : Poly n →+ ℚ :=
  (Finsupp.linearCombination ℚ (fun s : Pair n →₀ ℕ => weight s.support)).toAddMonoidHom.comp
    { toFun := fun p => AddMonoidAlgebra.coeff p
      map_add' := by intros; rfl
      map_zero' := rfl }

lemma evalMono (s : Pair n →₀ ℕ) (q : ℚ) :
    L (monomial s q) = q * weight s.support := by
  change Finsupp.linearCombination ℚ (fun s : Pair n →₀ ℕ => weight s.support)
    (Finsupp.single s q) = _
  simp

lemma evalVar (s : Pair n →₀ ℕ) (q : ℚ) (e : Pair n) :
    L (monomial s q * X e) = q * weight (insert e s.support) := by
  rw [X, monomial_mul_monomial, evalMono, mul_one, Finsupp.support_add_eq_union,
    Finsupp.support_single _ one_ne_zero, union_comm, singleton_union]

lemma evalTwo (s : Pair n →₀ ℕ) (q : ℚ) (e f : Pair n) :
    L (monomial s q * (X e * X f)) =
      q * weight (insert f (insert e s.support)) := by
  rw [← mul_assoc, X, monomial_mul_monomial, evalVar, mul_one, Finsupp.support_add_eq_union,
    Finsupp.support_single _ one_ne_zero, union_comm s.support, singleton_union]

lemma bad_weight {S : Finset (Pair n)} (h : ¬Good S) : weight S = 0 := by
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
    ∑ j : Fin n, weight (insert (i,j) S) = weight S := by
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
      have ev (j : Fin n) : weight (insert (i,j) S) =
          if j ∉ T then (Nat.factorial (n - (S.card+1)) : ℚ) else 0 := by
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

lemma row (i : Fin (n+1)) (a : Poly n) (hn : 1 ≤ n) (ha : a.totalDegree ≤ n-1) :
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

lemma collision (i k : Fin (n+1)) (j : Fin n) (h : i < k) (b : Poly n) :
    L (b * (X (i,j) * X (k,j))) = 0 := by
  rw [b.as_sum, Finset.sum_mul, map_sum]
  apply Finset.sum_eq_zero
  intro s _
  rw [evalTwo,bad_weight,mul_zero]
  intro g
  exact h.ne (congrArg Prod.fst (g (i,j) (by simp) (k,j) (by simp) (.inr rfl)))

lemma boolEq (v : Pair n) (q : Poly n) :
    L (q * (X v ^ 2 - X v)) = 0 := by
  rw [q.as_sum, Finset.sum_mul, map_sum]
  apply Finset.sum_eq_zero
  intro s _
  rw [mul_sub, map_sub, pow_two, evalTwo, evalVar, insert_idem, sub_self]

lemma nonzero (n : ℕ) : L (1 : Poly n) ≠ 0 := by
  have emp : Good (∅ : Finset (Pair n)) := by simp [Good]
  rw [← map_one (C : ℚ →+* Poly n), C_apply, evalMono, Finsupp.support_zero, weight,
    ite_eq_left emp, card_empty, Nat.sub_zero, one_mul]
  exact_mod_cast (Nat.factorial_ne_zero n)

end
end PHP

theorem OG.Sa31b08d0f493b9a35a07b4f4a41e0a32 :
    ∀ n : ℕ, 1 ≤ n → ¬ ∃ (a : Fin (n + 1) → MvPolynomial (Fin (n + 1) × Fin n) ℚ) (b : Fin n → Fin (n + 1) → Fin (n + 1) → MvPolynomial (Fin (n + 1) × Fin n) ℚ) (q : Fin (n + 1) × Fin n → MvPolynomial (Fin (n + 1) × Fin n) ℚ), (∀ i, (a i).totalDegree ≤ n - 1) ∧ (∀ j i k, (b j i k).totalDegree ≤ n - 1) ∧ (∀ v, (q v).totalDegree ≤ n - 1) ∧ ∑ i, a i * (∑ j, MvPolynomial.X (i, j) - 1) + ∑ j, ∑ i, ∑ k, (if i < k then b j i k * (MvPolynomial.X (i, j) * MvPolynomial.X (k, j)) else 0) + ∑ v, q v * (MvPolynomial.X v ^ 2 - MvPolynomial.X v) = 1
     := by
  intro n hn ex
  obtain ⟨a,b,q,ha,_hb,_hq,h⟩ := ex
  have rows : PHP.L (∑ i, a i * ((∑ j, MvPolynomial.X (i,j)) - 1)) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero (fun i _ => PHP.row i (a i) hn (ha i))
  have pairs : PHP.L (∑ j, ∑ i, ∑ k,
      if i < k then b j i k * (MvPolynomial.X (i,j) * MvPolynomial.X (k,j)) else 0) = 0 := by
    simp only [map_sum]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_
    split
    · exact PHP.collision _ _ _ (by assumption) _
    · exact map_zero _
  have bits : PHP.L (∑ v, q v * (MvPolynomial.X v ^ 2 - MvPolynomial.X v)) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero (fun v _ => PHP.boolEq v (q v))
  apply PHP.nonzero n
  rw [← h, map_add, map_add, rows, pairs, bits, add_zero, add_zero]
