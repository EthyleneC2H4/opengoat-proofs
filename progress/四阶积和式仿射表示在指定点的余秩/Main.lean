import Mathlib

-- Formalized with Codex assistance.
namespace SmoothDet
open Finset Matrix Module
noncomputable section
variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ

-- A nonzero first variation forces some single-column replacement to be invertible.
lemma vary (A B : M) : HasDerivAt (fun t : ℂ => (A + t • B).det)
    (∑ j, (A.updateCol j (B.col j)).det) 0 := by
  let f := fun (σ : Equiv.Perm (Fin n)) (i : Fin n) (t : ℂ) => A (σ i) i + t * B (σ i) i
  have h (σ : Equiv.Perm (Fin n)) (i : Fin n) :
      HasDerivAt (f σ i) (B (σ i) i) 0 := by
    simpa [f] using (((hasDerivAt_id' (0:ℂ)).mul_const (B (σ i) i)).const_add (A (σ i) i))
  have g (σ : Equiv.Perm (Fin n)) :
      HasDerivAt (fun t : ℂ => (↑(Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, f σ i t)
      (∑ j, (↑(Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, (A.updateCol j (B.col j)) (σ i) i) 0 := by
    have rwprod (j : Fin n) : (∏ i, (A.updateCol j (B.col j)) (σ i) i) =
        (∏ i ∈ univ.erase j, A (σ i) i) * B (σ j) j := by
      rw [← Finset.prod_erase_mul _ _ (mem_univ j)]
      congr 1
      · apply prod_congr rfl
        intro i hi
        simp [(mem_erase.mp hi).1]
      · simp
    simp_rw [rwprod]
    rw [← Finset.mul_sum]
    apply HasDerivAt.const_mul
    simpa [f,smul_eq_mul] using (HasDerivAt.fun_finsetProd (u := univ)
      (f := f σ) (f' := fun i => B (σ i) i) (fun i _ => h σ i))
  simp_rw [Matrix.det_apply']
  rw [sum_comm (s := univ) (t := (univ : Finset (Equiv.Perm (Fin n))))]
  exact HasDerivAt.fun_sum (fun σ _ => g σ)

lemma corank (A B : M) (h : ∀ t : ℂ, (A + t • B).det = 6*t) : A.rank = n - 1 := by
  have hz : A.det = 0 := by simpa using h 0
  have dp := vary A B
  rw [show (fun t : ℂ => (A + t • B).det) = fun t => 6*t from funext h] at dp
  have de := dp.unique ((hasDerivAt_id' (0:ℂ)).const_mul 6)
  have ex : ∃ j, (A.updateCol j (B.col j)).det ≠ 0 := by
    by_contra! hh
    simp [hh] at de
  obtain ⟨j,hj⟩ := ex
  let W := A.mulVecLin.ker
  let s : W →ₗ[ℂ] ℂ := (LinearMap.proj j).comp W.subtype
  have inj : Function.Injective s := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v ve
    change v.val j = 0 at ve
    have e : A *ᵥ v.val = 0 := v.property
    have e' : (A.updateCol j (B.col j)) *ᵥ v.val = 0 := by
      rw [← e]
      funext i
      simp only [Matrix.mulVec, dotProduct]
      apply sum_congr rfl
      intro l _
      by_cases eq : l = j
      · simp [eq,ve]
      · simp [eq]
    apply Subtype.ext
    by_contra ne
    exact hj (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v.val,ne,e'⟩)
  have small : finrank ℂ W ≤ 1 := by simpa using LinearMap.finrank_le_finrank_of_injective inj
  have pos : finrank ℂ W ≠ 0 := by
    obtain ⟨v,hv,ev⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
    intro he
    have m : v ∈ W := ev
    rw [Submodule.finrank_eq_zero.mp he] at m
    exact hv m
  have d := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi,Fintype.card_fin] at d
  unfold Matrix.rank
  unfold W at small pos
  omega
end
end SmoothDet
theorem OG.S8c8e09bdfe010a15c86f3b13e1d40c37 :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (B : Fin 4 → Fin 4 → Matrix (Fin n) (Fin n) ℂ), (∀ X : Matrix (Fin 4) (Fin 4) ℂ, (∑ σ : Equiv.Perm (Fin 4), ∏ i, X i (σ i)) = (A + ∑ i, ∑ j, X i j • B i j).det) → let M0 : Matrix (Fin 4) (Fin 4) ℂ := fun i j => if i = 0 ∧ j = 0 then -3 else 1; (A + ∑ i, ∑ j, M0 i j • B i j).rank = n - 1 := by
  intro n A B hp M0
  apply SmoothDet.corank _ (B 0 0)
  intro t
  let X : Matrix (Fin 4) (Fin 4) ℂ := fun i j => M0 i j + (if i = 0 then if j = 0 then t else 0 else 0)
  have eq : A + ∑ i, ∑ j, X i j • B i j =
      A + ∑ i, ∑ j, M0 i j • B i j + t • B 0 0 := by
    simp [X,add_smul,ite_smul,Finset.sum_add_distrib,add_assoc]
  rw [← eq, ← hp]
  have e (σ : Equiv.Perm (Fin 4)) : ∏ i, X i (σ i) =
      (if σ 0 = 0 then -3 + t else 1) := by
    by_cases h : σ 0 = 0 <;> simp [Fin.prod_univ_four, X, M0, h]
  have count : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => σ 0 = 0)).card = 6 := by
    decide +kernel
  have rest : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => ¬σ 0 = 0)).card = 18 := by
    decide +kernel
  simp_rw [e]
  rw [Finset.sum_ite]
  simp only [Finset.sum_const,count,rest,nsmul_eq_mul]
  ring
