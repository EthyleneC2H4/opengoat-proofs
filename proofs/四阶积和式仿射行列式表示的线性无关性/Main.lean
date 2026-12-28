import Mathlib

-- Formalized with Codex assistance.
namespace NoDirection
open Finset
abbrev I := Fin 4
abbrev Mat := Matrix I I ℂ
noncomputable def P (X : Mat) := ∑ σ : Equiv.Perm I, ∏ i, X i (σ i)

-- Probe c along a partial permutation with the ith row missing.
lemma detect (c : Mat) (hc : ∀ M : Mat, ∀ t : ℂ, P (M + t • c) = P M)
    (i j : I) : c i j = 0 := by
  let τ := Equiv.swap i j
  let M : Mat := fun a b => if a ≠ i ∧ τ a = b then 1 else 0
  let f : Equiv.Perm I → ℂ → ℂ := fun σ t => ∏ r, (M r (σ r) + t * c r (σ r))
  have step (σ : Equiv.Perm I) :
      HasDerivAt (f σ) (if σ = τ then c i j else 0) (0 : ℂ) := by
    let g : ℂ → ℂ := fun t => ∏ r ∈ univ.erase i, (M r (σ r) + t * c r (σ r))
    have gdiff : DifferentiableAt ℂ g 0 := by unfold g; fun_prop
    have eq : f σ = fun t => (t * c i (σ i)) * g t := by
      funext t
      unfold f g
      rw [← Finset.mul_prod_erase _ _ (mem_univ i)]
      simp [M]
    have ev : g 0 = if σ = τ then 1 else 0 := by
      have one : (∀ r ∈ univ.erase i, r ≠ i ∧ τ r = σ r) ↔ σ = τ := by
        constructor
        · intro e
          apply Equiv.ext; intro a
          by_cases h : a = i
          · subst a
            obtain ⟨r,hr⟩ := τ.surjective (σ i)
            by_cases hri : r = i
            · subst r; exact hr.symm
            have re := (e r (by simp [hri])).2
            exact (hri (σ.injective (re.symm.trans hr))).elim
          · exact (e a (by simp [h])).2.symm
        · rintro rfl r hr
          exact ⟨(mem_erase.mp hr).1,rfl⟩
      simp only [g,zero_mul,add_zero,M,Finset.prod_boole,one]
    rw [eq]
    have dt := ((hasDerivAt_id' (0:ℂ)).mul_const (c i (σ i))).mul gdiff.hasDerivAt
    by_cases h : σ = τ
    · subst σ
      simpa [ev,τ] using! dt
    · simpa [ev,h] using! dt
  have ds := HasDerivAt.fun_sum (u := univ) (A := f)
    (A' := fun σ => if σ = τ then c i j else 0) (fun σ _ => step σ)
  have ep : (fun t => ∑ σ, f σ t) = fun _ => P M := by
    funext t
    exact hc M t
  rw [ep,Finset.sum_ite_eq', ite_eq_left (mem_univ τ)] at ds
  exact ds.unique (hasDerivAt_const _ _)

end NoDirection

theorem OG.S62c6a4b6b0049e5bc26ec06302150842 :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (B : Fin 4 → Fin 4 → Matrix (Fin n) (Fin n) ℂ), (∀ X : Matrix (Fin 4) (Fin 4) ℂ, (∑ σ : Equiv.Perm (Fin 4), ∏ i, X i (σ i)) = (A + ∑ i, ∑ j, X i j • B i j).det) → LinearIndependent ℂ (fun p : Fin 4 × Fin 4 => B p.1 p.2) := by
  intro n A B hp
  rw [Fintype.linearIndependent_iff]
  intro c h x
  rw [Fintype.sum_prod_type] at h
  let C : NoDirection.Mat := fun i j => c (i,j)
  apply NoDirection.detect C _ x.1 x.2
  intro M t
  unfold NoDirection.P
  rw [hp, hp]
  congr 2
  have app (i j : Fin 4) : (M + t • C) i j = M i j + t * c (i,j) := rfl
  change ∑ i, ∑ j, c (i,j) • B i j = 0 at h
  simp only [app, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, h, smul_zero, add_zero]
