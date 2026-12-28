import Mathlib

-- Formalized with Codex assistance.
open MvPolynomial Finset in
theorem OG.S4212640e1ed1aad261f35c6d0aa6a16f :
    ∀ (n : ℕ) (p : MvPolynomial (Fin n) (ZMod 2)), (∀ x : Fin n → ZMod 2, MvPolynomial.eval x p = if x = 0 then 0 else 1) → n ≤ p.totalDegree := by
  intro n p h
  by_contra! lt
  -- The complement of OR is supported at just the origin.
  let f := 1 - p
  have low : f.totalDegree < (Fintype.card (ZMod 2) - 1) * Fintype.card (Fin n) := by
    apply (MvPolynomial.totalDegree_sub 1 p).trans_lt
    simpa [ZMod.card] using lt
  have s := MvPolynomial.sum_eval_eq_zero f low
  have zero (x : Fin n → ZMod 2) (_ : x ∈ univ) (hx : x ≠ 0) : eval x f = 0 := by
    simp [f,h,hx]
  rw [Finset.sum_eq_single_of_mem 0 (mem_univ _) zero] at s
  unfold f at s
  rw [map_sub,map_one,h] at s
  simp at s
