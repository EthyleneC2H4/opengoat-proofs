import Mathlib

-- Formalized with Codex assistance.
namespace TraceSeven
open MvPolynomial

abbrev V := Fin 3 × Fin 2 × Fin 2
abbrev Coeff := V → ℚ

def e (k : Fin 3) (i j : Fin 2) : Coeff := Pi.single (k,i,j) 1

noncomputable def lin (a : Coeff) : MvPolynomial V ℚ := ∑ v, C (a v) * X v

@[simp] lemma lin_e (k : Fin 3) (i j : Fin 2) :
    lin (e k i j) = X (k,i,j) := by
  simp [lin, e, Pi.single_apply, apply_ite C, ite_mul]

@[simp] lemma lin_add (a b : Coeff) : lin (a + b) = lin a + lin b := by
  simp [lin, add_mul, Finset.sum_add_distrib]

@[simp] lemma lin_sub (a b : Coeff) : lin (a - b) = lin a - lin b := by
  simp [lin, sub_mul, Finset.sum_sub_distrib]

-- The third form pairs each output matrix with the transpose of the last argument.
def coeff : Fin 7 → Fin 3 → Coeff :=
  ![![e 0 0 0 + e 0 1 1, e 1 0 0 + e 1 1 1, e 2 0 0 + e 2 1 1],
    ![e 0 1 0 + e 0 1 1, e 1 0 0, e 2 0 1 - e 2 1 1],
    ![e 0 0 0, e 1 0 1 - e 1 1 1, e 2 1 0 + e 2 1 1],
    ![e 0 1 1, e 1 1 0 - e 1 0 0, e 2 0 0 + e 2 0 1],
    ![e 0 0 0 + e 0 0 1, e 1 1 1, e 2 1 0 - e 2 0 0],
    ![e 0 1 0 - e 0 0 0, e 1 0 0 + e 1 0 1, e 2 1 1],
    ![e 0 0 1 - e 0 1 1, e 1 1 0 + e 1 1 1, e 2 0 0]]

end TraceSeven

open TraceSeven in
theorem OG.S22024a9dbe0496e34ad046223c9199fd :
    let T : MvPolynomial (Fin 3 × Fin 2 × Fin 2) ℚ := ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, MvPolynomial.X (0, i, j) * MvPolynomial.X (1, j, k) * MvPolynomial.X (2, k, i); let TC : MvPolynomial (Fin 3 × Fin 2 × Fin 2) ℂ := ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, MvPolynomial.X (0, i, j) * MvPolynomial.X (1, j, k) * MvPolynomial.X (2, k, i);
    
    ∃ c : Fin 7 → Fin 3 → (Fin 3 × Fin 2 × Fin 2 → ℚ), T = ∑ l, ∏ m, ∑ v, MvPolynomial.C (c l m v) * MvPolynomial.X v := by
  intro T _TC
  refine ⟨coeff, ?_⟩
  change T = ∑ l, ∏ m, lin (coeff l m)
  simp [T, Fin.sum_univ_succ, Fin.prod_univ_three, coeff]
  ring
