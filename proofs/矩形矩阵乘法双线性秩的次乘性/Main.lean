import Mathlib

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
