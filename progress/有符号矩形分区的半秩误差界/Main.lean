import Mathlib

-- Formalized with Codex assistance.
private theorem signedLeaf :
    ∀ (X I : Type) [Fintype X] [DecidableEq X] [Fintype I] (S T : I → Finset X), ∀ (H : X → X → ℤ) (s : I → ℤ), (∀ x y, H x y ^ 2 = 1) → (∀ i, s i ^ 2 = 1) → ∀ i, (s i * (∑ x ∈ S i, ∑ y ∈ T i, H x y)) = ((S i).card : ℤ) * (T i).card - 2 * (∑ x ∈ S i, ∑ y ∈ T i, (if H x y = s i then (0 : ℤ) else 1)) := by
  intro X I _ _ _ S T H s signs labels i
  -- A correct prediction contributes 1. A mistake reduces this contribution by 2.
  have cell (x y : X) :
      s i * H x y = 1 - 2 * (if H x y = s i then (0 : ℤ) else 1) := by
    have square : H x y ^ 2 = s i ^ 2 := (signs x y).trans (labels i).symm
    by_cases h : H x y = s i
    · rw [ite_eq_left h, h, ← sq, labels i]
      norm_num
    · have hn : H x y = -s i := (sq_eq_sq_iff_eq_or_eq_neg.mp square).resolve_left h
      rw [ite_eq_right h, hn, mul_neg, ← sq, labels i]
      norm_num
  simp only [Finset.mul_sum, cell, Finset.sum_sub_distrib]
  simp

open Finset
namespace SignedPartition

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I]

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

end SignedPartition

open Matrix Finset
namespace SignedPartition

variable {X I : Type} [Fintype X] [Fintype I]

/-- A rational symmetric projector onto the column space. -/
private theorem projector (M : Matrix X X ℚ) :
    ∃ P : Matrix X X ℚ, Pᵀ = P ∧ P * P = P ∧ P * M = M ∧ P.trace = M.rank := by
  let W := LinearMap.range M.mulVecLin
  let b := Module.finBasis ℚ W
  let B : Matrix X (Fin M.rank) ℚ := Matrix.of fun x i => (b i).val x
  have space : LinearMap.range B.mulVecLin = W := by
    have er : Set.range B.col = W.subtype '' (Set.range b) := by
      rw [← Set.range_comp]
      rfl
    rw [Matrix.range_mulVecLin, er, ← Submodule.map_span, b.span_eq,
      Submodule.map_subtype_top]
  have rk : B.rank = M.rank := by
    rw [Matrix.rank, space]
    rfl
  have inv : IsUnit (Bᵀ * B).det := by
    rw [← isUnit_iff_isUnit_det, ← mulVec_surjective_iff_isUnit,
      mulVec_surjective_iff_rank_eq_card, rank_transpose_mul_self, rk, Fintype.card_fin]
  let D := (Bᵀ * B)⁻¹ * Bᵀ
  have left : D * B = 1 := by
    rw [show D = (Bᵀ * B)⁻¹ * Bᵀ from rfl, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ inv]
  have fixed : B * D * B = B := by rw [Matrix.mul_assoc, left, Matrix.mul_one]
  refine ⟨B * D, ?_, ?_, ?_, ?_⟩
  · dsimp [D]
    rw [transpose_mul, transpose_mul, transpose_nonsing_inv, transpose_mul,
        transpose_transpose, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, fixed]
  · ext i j
    have mem : M.col j ∈ LinearMap.range B.mulVecLin := by
      rw [space]
      change M.col j ∈ LinearMap.range M.mulVecLin
      rw [Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨j,rfl⟩
    obtain ⟨v, hv⟩ := mem
    rw [Matrix.mulVecLin_apply] at hv
    change ((B * D) *ᵥ (M.col j)) i = M.col j i
    rw [← hv, Matrix.mulVec_mulVec, fixed]
  · rw [trace_mul_comm, left, Matrix.trace_one, Fintype.card_fin]

private theorem frob (A B : Matrix X X ℚ) :
    (Aᵀ * B).trace = ∑ p : X × X, A p.1 p.2 * B p.1 p.2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]

theorem trace_rank (M : Matrix X X ℚ) :
    M.trace ^ 2 ≤ (M.rank : ℚ) * (Mᵀ * M).trace := by
  obtain ⟨P, sym, proj, pm, tr⟩ := projector M
  have cs := Finset.sum_mul_sq_le_sq_mul_sq univ
    (fun p : X × X => P p.1 p.2) (fun p : X × X => M p.1 p.2)
  simp only [sq, ← frob, sym, pm, proj, tr] at cs
  simpa only [sq] using cs

theorem factor_rank (U : Matrix X I ℚ) (V : Matrix I X ℚ) (D : Matrix I I ℚ)
    (cover : ∀ i j, (U * V) i j = 1) :
    2 * (U * D * V).rank ≤ Fintype.card I + 1 := by
  let col : Matrix X Unit ℚ := Matrix.of fun _ _ => 1
  let row : Matrix Unit X ℚ := Matrix.of fun _ _ => 1
  have one : U * V = col * row := by
    ext i j
    rw [cover]
    simp [col, row, Matrix.mul_apply]
  have h := Matrix.rank_mul_ge U V
  rw [one] at h
  have lo := Matrix.rank_mul_le_left col row
  have hi := Matrix.rank_le_card_width col
  have a := Matrix.rank_mul_le_left (U * D) V
  have b := Matrix.rank_mul_le_left U D
  have c := Matrix.rank_mul_le_right (U * D) V
  simp only [Fintype.card_unit] at hi
  omega

variable [DecidableEq X]

/-- The Frobenius norm of the product is dictated by column orthogonality. -/
private theorem energy (H Z : Matrix X X ℚ)
    (orth : Hᵀ * H = (Fintype.card X : ℚ) • (1 : Matrix X X ℚ))
    (signs : ∀ x y, Z x y ^ 2 = 1) :
    ((H * Zᵀ)ᵀ * (H * Zᵀ)).trace = (Fintype.card X : ℚ)^3 := by
  have zz : (Z * Zᵀ).trace = (Fintype.card X : ℚ)^2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.transpose_apply, ← sq, signs]
    simp [sq]
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc Hᵀ H, orth, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.trace_smul, zz, smul_eq_mul]
  ring

/-- The partition is encoded by U and V. Removing the sign diagonal gives
the all-ones matrix. Its rank is at most one, even for an empty domain. -/
theorem half_rank_bound (S T : I → Finset X)
    (part : ∀ x y, ∃! i, x ∈ S i ∧ y ∈ T i)
    (H : X → X → ℤ) (s : I → ℤ)
    (signs : ∀ x y, H x y ^ 2 = 1) (labels : ∀ i, s i ^ 2 = 1)
    (ortho : ∀ y z, (∑ x, H x y * H x z) = if y = z then (Fintype.card X : ℤ) else 0) :
    ((Fintype.card X : ℤ)^2 -
      2 * (∑ i, ∑ x ∈ S i, ∑ y ∈ T i, if H x y = s i then (0 : ℤ) else 1)) ^ 2 ≤
      (↑((Fintype.card I + 1) / 2) : ℤ) * (Fintype.card X : ℤ)^3 := by
  classical
  let U : Matrix X I ℚ := Matrix.of fun x i => if x ∈ S i then 1 else 0
  let V : Matrix I X ℚ := Matrix.of fun i y => if y ∈ T i then 1 else 0
  let D : Matrix I I ℚ := Matrix.diagonal fun i => (s i : ℚ)
  let Z := U * D * V
  let Hq : Matrix X X ℚ := Matrix.of fun x y => (H x y : ℚ)
  have cover (x y : X) : (U * V) x y = 1 := by
    obtain ⟨i,⟨hi,hj⟩,uniq⟩ := part x y
    rw [Matrix.mul_apply, sum_eq_single_of_mem i (mem_univ _)]
    · simp [U,V,hi,hj]
    · intro j _ ne
      by_cases h : x ∈ S j
      · have no : y ∉ T j := fun hy => ne (uniq j ⟨h,hy⟩)
        simp [V, no]
      · simp [U,h]
  have z_entry (x y : X) : Z x y = ∑ i, U x i * s i * V i y := by
    dsimp only [Z, D]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal]
  have zsq (x y : X) : (Z x y)^2 = 1 := by
    obtain ⟨i,⟨hi,hj⟩,uniq⟩ := part x y
    rw [z_entry, sum_eq_single_of_mem i (mem_univ _)]
    · simp only [U, V, Matrix.of_apply, ite_eq_left hi, ite_eq_left hj, one_mul, mul_one]
      exact_mod_cast labels i
    · intro j _ ne
      by_cases h : x ∈ S j
      · have no : y ∉ T j := fun hy => ne (uniq j ⟨h,hy⟩)
        simp [V,no]
      · simp [U,h]
  have ho : Hqᵀ * Hq = (Fintype.card X : ℚ) • (1 : Matrix X X ℚ) := by
    ext y z
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, Hq, Matrix.of_apply]
    have q := congrArg (fun a : ℤ => (a : ℚ)) (ortho y z)
    by_cases he : y = z <;> simpa [he] using q
  let errors (i : I) := ∑ x ∈ S i, ∑ y ∈ T i, if H x y = s i then (0 : ℤ) else 1
  let bias := (Fintype.card X : ℤ)^2 - 2 * ∑ i, errors i
  have trace_eq : (Hq * Zᵀ).trace = (bias : ℚ) := by
    rw [Matrix.trace_mul_comm, frob]
    simp_rw [z_entry, Finset.sum_mul]
    rw [Finset.sum_comm]
    have term (i : I) :
        (∑ p : X × X, U p.1 i * s i * V i p.2 * Hq p.1 p.2) =
          ((s i * ∑ x ∈ S i, ∑ y ∈ T i, H x y : ℤ) : ℚ) := by
      rw [Fintype.sum_prod_type, Int.cast_mul, Int.cast_sum, Finset.mul_sum]
      rw [← show univ.filter (fun x => x ∈ S i) = S i by simp, sum_filter]
      apply sum_congr rfl
      intro x _
      by_cases hx : x ∈ S i
      · rw [ite_eq_left hx, Int.cast_sum, Finset.mul_sum]
        rw [← show univ.filter (fun y => y ∈ T i) = T i by simp, sum_filter]
        apply sum_congr rfl
        intro y _
        by_cases hy : y ∈ T i <;> simp [U, V, Hq, hx, hy]
      · simp [U,hx]
    simp_rw [term]
    rw [← Int.cast_sum]
    congr 1
    simp_rw [signedLeaf X I S T H s signs labels]
    rw [sum_sub_distrib, partition_area S T part, ← mul_sum]
  have rank_bound : 2 * (Hq * Zᵀ).rank ≤ Fintype.card I + 1 := by
    have le := Matrix.rank_mul_le_right Hq Zᵀ
    rw [Matrix.rank_transpose] at le
    exact (Nat.mul_le_mul_left 2 le).trans (factor_rank U V D cover)
  have tr := trace_rank (Hq * Zᵀ)
  rw [trace_eq, energy Hq Z ho zsq] at tr
  have rk : (Hq * Zᵀ).rank ≤ (Fintype.card I + 1) / 2 := by omega
  have rkq : ((Hq * Zᵀ).rank : ℚ) ≤ (↑((Fintype.card I + 1) / 2) : ℚ) := by
    exact_mod_cast rk
  have final : (bias : ℚ)^2 ≤
      (↑((Fintype.card I + 1) / 2) : ℚ) * (Fintype.card X : ℚ)^3 :=
    tr.trans (mul_le_mul_of_nonneg_right rkq (by positivity))
  change bias^2 ≤ (↑((Fintype.card I + 1) / 2) : ℤ) * (Fintype.card X : ℤ)^3
  apply (Int.cast_le (R := ℚ)).mp
  push_cast
  exact final

end SignedPartition

-- Same hypotheses as the public statement of 6e6f1a05c36c.
theorem OG.S519aa7685adbf7b825277cbf566ae4fe :
    ∀ (X I : Type) [Fintype X] [DecidableEq X] [Fintype I] (S T : I → Finset X), (∀ x y : X, ∃! i : I, x ∈ S i ∧ y ∈ T i) → ∀ (H : X → X → ℤ) (s : I → ℤ), (∀ x y, H x y ^ 2 = 1) → (∀ i, s i ^ 2 = 1) → (∀ y z, (∑ x, H x y * H x z) = if y = z then (Fintype.card X : ℤ) else 0) → ((Fintype.card X : ℤ) ^ 2 - 2 * (∑ i, (∑ x ∈ S i, ∑ y ∈ T i, (if H x y = s i then (0 : ℤ) else 1)))) ^ 2 ≤ (↑((Fintype.card I + 1) / 2) : ℤ) * (Fintype.card X : ℤ) ^ 3 := by
  intro X I _ _ _ S T part H s signs labels ortho
  exact SignedPartition.half_rank_bound S T part H s signs labels ortho
