import Mathlib

-- Formalized with Codex assistance.
namespace CubeRank
open Finset Matrix
abbrev Cube (a : ℕ) := Fin a → Bool
def wt {a} (x : Cube a) := (univ.filter (fun i => x i = true)).card
lemma wt_le {a} (x : Cube a) : wt x ≤ a := by
  simpa [wt] using card_le_univ (univ.filter (fun i => x i = true))
lemma realize {a j : ℕ} (h : j ≤ a) : ∃ x : Cube a, wt x = j := by
  obtain ⟨s,_,e⟩ := exists_subset_card_eq (s := (univ : Finset (Fin a))) (n := j) (by simpa)
  refine ⟨fun i => decide (i ∈ s), ?_⟩
  have he : (univ.filter (fun i : Fin a => decide (i ∈ s) = true)) = s := by ext; simp
  unfold wt; rw [he]; exact e
end CubeRank

open CubeRank Finset Matrix in
theorem OG.S71d88e7570ebc75789030f7e3a081e5c :
    ∀ (p : ℕ) [Fact (Nat.Prime p)] (a b k : ℕ), (Matrix.of (fun (x : Fin a → Bool) (y : Fin b → Bool) => ((Nat.choose ((Finset.univ.filter (fun i => x i = true)).card + (Finset.univ.filter (fun i => y i = true)).card) k : ℕ) : ZMod p))).rank = ((Finset.range (k + 1)).filter (fun j => j ≤ a ∧ k - j ≤ b)).card := by
  intro p hp a b k
  let J := (range (k+1)).filter (fun j => j ≤ a ∧ k-j ≤ b)
  let M : Matrix (Cube a) (Cube b) (ZMod p) :=
    Matrix.of fun x y => ((Nat.choose (wt x + wt y) k : ℕ) : ZMod p)
  change M.rank = J.card
  have bounds (j : J) : j.val ≤ k ∧ j.val ≤ a ∧ k - j.val ≤ b := by
    simpa [J,Nat.lt_succ_iff] using j.property
  apply le_antisymm
  · let L : Matrix (Cube a) J (ZMod p) := Matrix.of fun x j => Nat.choose (wt x) j.val
    let R : Matrix J (Cube b) (ZMod p) := Matrix.of fun j y => Nat.choose (wt y) (k - j.val)
    have e : M = L * R := by
      ext x y
      simp only [M, Matrix.of_apply, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Nat.cast_sum, Nat.cast_mul, Matrix.mul_apply, L, R]
      rw [← Finset.sum_subtype (p := fun j => j ∈ J) J (fun _ => Iff.rfl)
        (fun j => (Nat.choose (wt x) j : ZMod p) * Nat.choose (wt y) (k - j))]
      refine (sum_subset (filter_subset _ _) ?_).symm
      intro j hj hn
      have w := wt_le x
      have z := wt_le y
      by_cases h : a < j
      · simp [Nat.choose_eq_zero_of_lt (w.trans_lt h)]
      · have hy : b < k-j := by
          by_contra! no
          exact hn (mem_filter.mpr ⟨hj,not_lt.mp h,no⟩)
        simp [Nat.choose_eq_zero_of_lt (z.trans_lt hy)]
    rw [e]
    exact (Matrix.rank_mul_le_left L R).trans (by simpa using L.rank_le_card_width)
  · choose X hX using (fun i : J => realize (bounds i).2.1)
    choose Y hY using (fun i : J => realize (bounds i).2.2)
    let D := M.submatrix X Y
    have d (i j : J) : D i j = ((Nat.choose (i.val + (k - j.val)) k : ℕ) : ZMod p) := by
      simp [D,M,hX,hY]
    have e : D.IsLowerTriangular := by
      intro i j hij
      have le := (bounds j).1
      have ij : i.val < j.val := hij
      rw [d,Nat.choose_eq_zero_of_lt (show i.val + (k-j.val) < k by omega)]
      simp
    have det : D.det ≠ 0 := by
      rw [D.det_of_isLowerTriangular e]
      have one (i : J) : D i i = 1 := by
        rw [d,Nat.add_sub_of_le (bounds i).1,Nat.choose_self,Nat.cast_one]
      simp [one]
    have lo : D.rank ≤ M.rank := M.rank_submatrix_le X Y
    rw [Matrix.rank_of_det_ne_zero det] at lo
    simpa using lo
