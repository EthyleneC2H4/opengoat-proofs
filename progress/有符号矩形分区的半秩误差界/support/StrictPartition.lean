import SignedRectangle

/-!
Strengthening of the squared partition bound in OpenGoat B2-164, task
6e6f1a05c36c. The file SignedRectangle.lean is the submitted proof for f9b4b9b62ea4.
This extension is a separate local result, developed with Codex assistance.
-/

namespace SignedPartition

open Finset

/-- The deficit of Cauchy–Schwarz is half the ordered sum of squared differences. -/
theorem pairIdentity {α : Type} (A : Finset α) (f : α → ℤ) :
    (∑ x ∈ A, ∑ y ∈ A, (f x - f y)^2) =
      2 * ((A.card : ℤ) * (∑ x ∈ A, (f x)^2) - (∑ x ∈ A, f x)^2) := by
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib]
  simp only [← mul_sum, ← sum_mul, sum_const, nsmul_eq_mul]
  ring

theorem cauchy {α : Type} (A : Finset α) (f : α → ℤ) :
    (∑ x ∈ A, f x)^2 ≤ (A.card : ℤ) * ∑ x ∈ A, (f x)^2 := by
  have pos : 0 ≤ ∑ x ∈ A, ∑ y ∈ A, (f x - f y)^2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rw [pairIdentity] at pos
  omega

theorem constant_of_tight {α : Type} (A : Finset α) (f : α → ℤ)
    (tight : (∑ x ∈ A, f x)^2 = (A.card : ℤ) * ∑ x ∈ A, (f x)^2) :
    ∀ x ∈ A, ∀ y ∈ A, f x = f y := by
  have zero : (∑ x ∈ A, ∑ y ∈ A, (f x - f y)^2) = 0 := by
    rw [pairIdentity, tight, sub_self, mul_zero]
  intro x hx y hy
  have row := (sum_eq_zero_iff_of_nonneg (f := fun i => ∑ j ∈ A, (f i - f j)^2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)).mp zero x hx
  have term := (sum_eq_zero_iff_of_nonneg (f := fun j => (f x - f j)^2)
    (fun _ _ => sq_nonneg _)).mp row y hy
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp term)

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I]

/-- A nonzero sum attains the bound with the *full* energy only
when the function is constant on the chosen subset and zero elsewhere. -/
theorem supported_of_tight (A : Finset X) (f : X → ℤ)
    (nz : (∑ x ∈ A, f x) ≠ 0)
    (tight : (∑ x ∈ A, f x)^2 = (A.card : ℤ) * ∑ x, (f x)^2) :
    ∃ c : ℤ, c ≠ 0 ∧ ∀ x, f x = if x ∈ A then c else 0 := by
  have ha : A.Nonempty := by
    by_contra h
    exact nz (by simp [not_nonempty_iff_eq_empty.mp h])
  have card : 0 < (A.card : ℤ) := by exact_mod_cast card_pos.mpr ha
  have le : (∑ x ∈ A, f x ^ 2) ≤ ∑ x, f x ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun _ _ _ => sq_nonneg _)
  have eq : (∑ x ∈ A, f x ^ 2) = ∑ x, f x ^ 2 := by
    apply le_antisymm le
    apply le_of_mul_le_mul_left _ card
    rw [← tight]
    exact cauchy A f
  have away := sum_sdiff (f := fun x => f x ^ 2) (subset_univ A)
  rw [eq, add_eq_right] at away
  rw [← eq] at tight
  obtain ⟨z, hz⟩ := ha
  have hconst := constant_of_tight A f tight
  refine ⟨f z, ?_, ?_⟩
  · intro h
    exact nz (sum_eq_zero fun x hx => (hconst x hx z hz).trans h)
  · intro x
    split
    · exact hconst x (by assumption) z hz
    · rename_i hx
      exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
        (f := fun x => f x ^ 2) (fun _ _ => sq_nonneg _)).mp away x
        (mem_sdiff.mpr ⟨mem_univ _,hx⟩))

/-- Column orthogonality also controls the scalar product between two row-sum vectors. -/
theorem cross (H : X → X → ℤ)
    (ortho : ∀ y z, (∑ x, H x y * H x z) = if y = z then (Fintype.card X : ℤ) else 0)
    (A B : Finset X) :
    (∑ x, (∑ y ∈ A, H x y) * (∑ z ∈ B, H x z)) =
      ((A ∩ B).card : ℤ) * (Fintype.card X : ℤ) := by
  calc
    _ = ∑ y ∈ A, ∑ z ∈ B, ∑ x, H x y * H x z := by
      simp_rw [sum_mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      rw [sum_comm]
    _ = _ := by
      simp_rw [ortho, sum_ite_eq]
      rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul]

theorem partition_area (S T : I → Finset X)
    (part : ∀ x y, ∃! i, x ∈ S i ∧ y ∈ T i) :
    (∑ i, ((S i).card : ℤ) * (T i).card) = (Fintype.card X : ℤ)^2 := by
  let tag := fun i x y => if x ∈ S i ∧ y ∈ T i then (1 : ℤ) else 0
  have one (x y : X) : ∑ i, tag i x y = 1 := by
    obtain ⟨i, hi, unique⟩ := part x y
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · exact ite_eq_left hi
    · exact fun j _ ne => ite_eq_right (fun h => ne (unique j h))
  have area (i : I) : ((S i).card : ℤ) * (T i).card = ∑ x, ∑ y, tag i x y := by
    have inner (x : X) : (∑ y, tag i x y) = if x ∈ S i then ((T i).card : ℤ) else 0 := by
      by_cases h : x ∈ S i <;> simp [tag,h]
    simp_rw [inner]
    rw [← sum_filter]
    simp
  simp_rw [area]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset I)) (t := (univ : Finset X)), one]
  simp [sq]

omit [Fintype X] [Fintype I] in
private theorem sameIndex (S T : I → Finset X)
    (part : ∀ x y, ∃! i, x ∈ S i ∧ y ∈ T i) (i j : I)
    (r : (S i ∩ S j).Nonempty) (c : (T i ∩ T j).Nonempty) : i = j := by
  obtain ⟨x, hx⟩ := r
  obtain ⟨y, hy⟩ := c
  obtain ⟨xi,xj⟩ := mem_inter.mp hx
  obtain ⟨yi,yj⟩ := mem_inter.mp hy
  exact (part x y).unique ⟨xi,yi⟩ ⟨xj,yj⟩

/-- For a partition with at least two labels, orthogonality prevents
simultaneous equality at all leaves at nonzero bias. -/
theorem strict_partition_bound (S T : I → Finset X)
    (part : ∀ x y, ∃! i, x ∈ S i ∧ y ∈ T i)
    (H : X → X → ℤ) (s : I → ℤ)
    (signs : ∀ x y, H x y ^ 2 = 1) (labels : ∀ i, s i ^ 2 = 1)
    (ortho : ∀ y z, (∑ x, H x y * H x z) = if y = z then (Fintype.card X : ℤ) else 0)
    (hX : 0 < Fintype.card X) (hI : 1 < Fintype.card I) :
    ((Fintype.card X : ℤ) ^ 2 -
       2 * (∑ i, ∑ x ∈ S i, ∑ y ∈ T i, if H x y = s i then (0 : ℤ) else 1)) ^ 2 <
      (Fintype.card I : ℤ) * (Fintype.card X : ℤ) ^ 3 := by
  let N := (Fintype.card X : ℤ)
  let m := (Fintype.card I : ℤ)
  have pn : 0 < N := by unfold N; exact_mod_cast hX
  have pm : 0 < m := by unfold m; exact_mod_cast (show 0 < Fintype.card I by omega)
  let row (i : I) (x : X) := ∑ y ∈ T i, H x y
  let score (i : I) := s i * ∑ x ∈ S i, row i x
  let cap (i : I) := ((S i).card : ℤ) * (T i).card * N
  have gram (i j : I) : (∑ x, row i x * row j x) = ((T i ∩ T j).card : ℤ) * N :=
    cross H ortho (T i) (T j)
  have cap_eq (i : I) : cap i = ((S i).card : ℤ) * ∑ x, (row i x)^2 := by
    have g := gram i i
    rw [inter_self] at g
    simp only [sq, g, cap, mul_assoc]
  have score_sq (i : I) : (score i)^2 = (∑ x ∈ S i, row i x)^2 := by
    simp [score, mul_pow, labels]
  have perLeaf (i : I) : (score i)^2 ≤ cap i := by
    rw [score_sq, cap_eq]
    refine (cauchy (S i) (row i)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have cap_sum : (∑ i, cap i) = N^3 := by
    dsimp only [cap]
    rw [← sum_mul, partition_area S T part]
    dsimp [N]
    ring
  have totalBias : (∑ i, score i) = N^2 -
       2 * (∑ i, ∑ x ∈ S i, ∑ y ∈ T i, if H x y = s i then (0 : ℤ) else 1) := by
    dsimp only [score, row]
    simp_rw [OG.Sb990495f1efbf5c2cde4109467b66453 X I S T H s signs labels]
    rw [sum_sub_distrib, partition_area S T part, ← mul_sum]
  rw [← totalBias]
  change (∑ i, score i)^2 < m * N^3
  have cs : (∑ i, score i)^2 ≤ m * ∑ i, (score i)^2 := by
    simpa only [card_univ] using cauchy univ score
  have sumLe : (∑ i, (score i)^2) ≤ N^3 :=
    (sum_le_sum fun i _ => perLeaf i).trans_eq cap_sum
  by_contra! rev
  have tightCS := le_antisymm cs ((mul_le_mul_of_nonneg_left sumLe pm.le).trans rev)
  have tightSum : (∑ i, (score i)^2) = ∑ i, cap i := by
    rw [cap_sum]
    exact le_antisymm sumLe (le_of_mul_le_mul_left (rev.trans cs) pm)
  have tight (i : I) : (score i)^2 = cap i :=
    (sum_eq_sum_iff_of_le (fun j _ => perLeaf j)).mp tightSum i (mem_univ _)
  have same (i j : I) : score i = score j :=
    constant_of_tight univ score (by simpa only [card_univ] using tightCS) i (mem_univ _) j (mem_univ _)
  have nz (i : I) : score i ≠ 0 := by
    intro hi
    have hz : (∑ j, score j) = 0 := sum_eq_zero fun j _ => (same j i).trans hi
    rw [hz, zero_pow (by decide)] at rev
    exact (not_lt_of_ge rev) (by positivity)
  have support (i : I) : ∃ c : ℤ, c ≠ 0 ∧ ∀ x, row i x = if x ∈ S i then c else 0 := by
    apply supported_of_tight
    · intro h
      exact nz i (by simp [score,h])
    · rw [← score_sq, tight, cap_eq]
  choose val nonzero form using support
  -- The Gram identity gives the same pattern of intersections on both sides.
  have overlap (i j : I) : (S i ∩ S j).Nonempty ↔ (T i ∩ T j).Nonempty := by
    have iden : ((S i ∩ S j).card : ℤ) * (val i * val j) =
        ((T i ∩ T j).card : ℤ) * N := by
      rw [← gram]
      have repr (x : X) : row i x * row j x =
          if x ∈ S i ∩ S j then val i * val j else 0 := by
        rw [form, form]
        by_cases hi : x ∈ S i <;> by_cases hj : x ∈ S j <;> simp [hi,hj]
      simp_rw [repr]
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    have test := congrArg (fun z : ℤ => z ≠ 0) iden
    simpa [mul_ne_zero_iff, nonzero, pn.ne', ← not_nonempty_iff_eq_empty] using Iff.of_eq test
  obtain ⟨i,j,ine⟩ := Fintype.one_lt_card_iff.mp hI
  have rows : (S i).Nonempty := by
    by_contra h
    exact nz i (by simp [score,not_nonempty_iff_eq_empty.mp h])
  have cols : (T j).Nonempty := by
    by_contra h
    exact nz j (by simp [score,row,not_nonempty_iff_eq_empty.mp h])
  obtain ⟨x,hx⟩ := rows
  obtain ⟨y,hy⟩ := cols
  obtain ⟨k,⟨hk,hk'⟩,_⟩ := part x y
  have l : (S i ∩ S k).Nonempty := ⟨x, mem_inter.mpr ⟨hx,hk⟩⟩
  have r : (T k ∩ T j).Nonempty := ⟨y, mem_inter.mpr ⟨hk',hy⟩⟩
  exact ine ((sameIndex S T part i k l ((overlap i k).mp l)).trans
    (sameIndex S T part k j ((overlap k j).mpr r) r))

end SignedPartition
