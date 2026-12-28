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

-- Formalized with Codex assistance.
namespace BilinProduct
open Matrix
abbrev M (n m : ℕ) := Matrix (Fin n) (Fin m) ℚ
variable {n m n' m' : ℕ}
abbrev pair {a b : ℕ} (i : Fin a) (j : Fin b) := finProdFinEquiv (i,j)

def block (i' : Fin n') (j' : Fin m') : M (n*n') (m*m') →ₗ[ℚ] M n m where
  toFun A i j := A (pair i i') (pair j j')
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def grid (u : M n m →ₗ[ℚ] ℚ) : M (n*n') (m*m') →ₗ[ℚ] M n' m' where
  toFun A i' j' := u (block i' j' A)
  map_add' := by
    intro x y; ext i j
    change u (block i j (x+y)) = u (block i j x) + u (block i j y)
    rw [map_add,map_add]
  map_smul' := by
    intro r x; ext i j
    change u (block i j (r • x)) = r • u (block i j x)
    rw [map_smul,map_smul]

def out (W : M n m) (W' : M n' m') : M (n*n') (m*m') :=
  fun i j => W (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
    W' (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2

end BilinProduct

open BilinProduct in
theorem OG.Scce617b87579554ea1de8d841f12e92c :
    let BR : ℕ → ℕ → ℕ → ℕ → Prop := fun n m p r => ∃ (u : Fin r → Matrix (Fin n) (Fin m) ℚ →ₗ[ℚ] ℚ) (v : Fin r → Matrix (Fin m) (Fin p) ℚ →ₗ[ℚ] ℚ) (w : Fin r → Matrix (Fin n) (Fin p) ℚ), ∀ A B, A * B = ∑ i, (u i A * v i B) • w i; ∀ n m p r n' m' p' r' : ℕ, BR n m p r → BR n' m' p' r' → BR (n * n') (m * m') (p * p') (r * r') := by
  intro BR n m p r n' m' p' r' h h'
  obtain ⟨u,v,w,h⟩ := h
  obtain ⟨u',v',w',h'⟩ := h'
  let t : Fin (r*r') ≃ Fin r × Fin r' := finProdFinEquiv.symm
  refine ⟨fun s => (u' (t s).2).comp (grid (u (t s).1)),
    fun s => (v' (t s).2).comp (grid (v (t s).1)),
    fun s => out (w (t s).1) (w' (t s).2), ?_⟩
  intro A B
  ext i k
  obtain ⟨⟨i,i'⟩,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨k,k'⟩,rfl⟩ := finProdFinEquiv.surjective k
  rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type,Finset.sum_comm]
  simp_rw [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [← Equiv.sum_comp (finProdFinEquiv (m := r) (n := r')), Fintype.sum_prod_type]
  change ∑ j' : Fin m', ((block i' j' A : M n m) * (block j' k' B : M m p)) i k = _
  simp_rw [h,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.sum_mul]
  change ((grid (u s) A : M n' m') * (grid (v s) B : M m' p')) i' k' * w s i k = _
  rw [h']
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul,LinearMap.comp_apply,
    t,out,Equiv.symm_apply_apply]
  apply Finset.sum_congr rfl
  intro l _
  ring

-- Local application of the coefficients in R15.3 and the theorem in R15.5.
-- This appendix is separate from both hand-ins. Formalized with Codex assistance.
namespace Consequence
open Matrix BilinProduct TraceSeven

def BR (n m p r : ℕ) : Prop :=
  ∃ (u : Fin r → M n m →ₗ[ℚ] ℚ) (v : Fin r → M m p →ₗ[ℚ] ℚ) (w : Fin r → M n p),
    ∀ A B, A * B = ∑ i, (u i A * v i B) • w i

-- Evaluate a linear form on the indicated block of four variables.
def form (l : Fin 7) (k : Fin 3) : M 2 2 →ₗ[ℚ] ℚ where
  toFun A := ∑ i, ∑ j, coeff l k (k,i,j) * A i j
  map_add' := by intros; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c X
    simp [smul_eq_mul, mul_add, mul_left_comm]

-- For tr(WZ) the coefficient of Z_{j,i} is W_{i,j}.
def output (l : Fin 7) : M 2 2 := fun i j => coeff l 2 (2,j,i)

set_option maxHeartbeats 2400000 in
lemma seven : BR 2 2 2 7 := by
  refine ⟨fun l => form l 0, fun l => form l 1, output, ?_⟩
  intro A B
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_succ,form,output,coeff,e,Pi.single_apply,
      smul_eq_mul] <;> ring

lemma one : BR 1 1 1 1 := by
  let r : M 1 1 →ₗ[ℚ] ℚ :=
    { toFun := fun X => X 0 0
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  refine ⟨fun _ => r, fun _ => r, fun _ _ _ => 1, ?_⟩
  intro A B
  ext i j
  fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  change A 0 0 * B 0 0 = (A 0 0 * B 0 0) * 1
  exact (mul_one _).symm

theorem powers (d : ℕ) : BR (2^d) (2^d) (2^d) (7^d) := by
  induction d with
  | zero => simpa using one
  | succ d ih =>
    rw [pow_succ,pow_succ]
    exact OG.Scce617b87579554ea1de8d841f12e92c _ _ _ _ _ _ _ _ ih seven

end Consequence
