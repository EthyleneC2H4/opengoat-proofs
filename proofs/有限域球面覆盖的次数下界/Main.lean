import Mathlib

-- Formalized with Codex assistance.
namespace SphereCover
open MvPolynomial Finset

-- The exceptional point may be anywhere, and the equations need not have equal degrees.
theorem degree_budget {K I J : Type} [Field K] [Fintype K] [Fintype I] [Fintype J]
    (f : J → MvPolynomial I K) (a : I → K) (h : ∀ j, eval a (f j) ≠ 0)
    (cover : ∀ x : I → K, x ≠ a → ∃ j, eval x (f j) = 0) :
    Fintype.card I * (Fintype.card K - 1) ≤ ∑ j, (f j).totalDegree := by
  classical
  let F := ∏ j, f j
  have at_a : eval a F ≠ 0 := by
    unfold F; rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => h j)
  have gone (x : I → K) (ne : x ≠ a) : eval x F = 0 := by
    obtain ⟨j,hj⟩ := cover x ne
    unfold F
    rw [map_prod]
    exact prod_eq_zero (mem_univ j) hj
  by_contra! insufficient
  have b : F.totalDegree < (Fintype.card K - 1) * Fintype.card I :=
    (totalDegree_finsetProd univ f).trans_lt (by rwa [Nat.mul_comm])
  have s := MvPolynomial.sum_eval_eq_zero F b
  rw [sum_eq_single_of_mem a (mem_univ _) (fun x _ hx => gone x hx)] at s
  exact at_a s

end SphereCover
open MvPolynomial Finset in
theorem OG.S3bbd329a859d1e6e4a1b427708e76ea9 :
    ∀ (p : ℕ), p.Prime → ∀ (n m : ℕ) (c : Fin m → Fin n → ZMod p) (r : Fin m → ZMod p), (∀ j, ∑ i, (c j i) ^ 2 ≠ r j) → (∀ x : Fin n → ZMod p, x ≠ 0 → ∃ j, ∑ i, (x i - c j i) ^ 2 = r j) → n * (p - 1) ≤ 2 * m := by
  intro p prime n m c r clean cover
  let _ : Fact p.Prime := ⟨prime⟩
  let f (j : Fin m) : MvPolynomial (Fin n) (ZMod p) :=
    (∑ i, (X i - C (c j i))^2) - C (r j)
  have avoid (j) : eval (0 : Fin n → ZMod p) (f j) ≠ 0 := by
    simpa [f, map_sum,sub_ne_zero] using clean j
  have hit (x : Fin n → ZMod p) (hx : x ≠ 0) : ∃ j, eval x (f j) = 0 := by
    obtain ⟨j,hj⟩ := cover x hx
    exact ⟨j,by simp [f,map_sum,hj]⟩
  have deg (j : Fin m) : (f j).totalDegree ≤ 2 := by
    refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
    refine totalDegree_finsetSum_le (fun i _ => (totalDegree_pow _ _).trans ?_)
    have e : (X i - C (c j i)).totalDegree ≤ 1 := (totalDegree_sub _ _).trans (by simp)
    omega
  have bound := SphereCover.degree_budget f 0 avoid hit
  rw [ZMod.card, Fintype.card_fin] at bound
  calc
    _ ≤ ∑ j, (f j).totalDegree := bound
    _ ≤ ∑ _j : Fin m, 2 := Finset.sum_le_sum (fun j _ => deg j)
    _ = 2*m := by simp [mul_comm]
