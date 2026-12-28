import Mathlib

-- Formalized with Codex assistance.
namespace TermMatch
open Finset Equiv Matrix MvPolynomial
variable {n : ℕ}
abbrev Cell (n : ℕ) := Fin n × Fin n
def graph (σ : Perm (Fin n)) : Finset (Cell n) := univ.image (fun i => (σ i, i))
def placed (π : Perm (Cell n)) (τ : Perm (Fin n)) := univ.image (fun i => π (τ i, i))

lemma graph_inj : Function.Injective (@graph n) := by
  intro σ τ h
  apply Equiv.ext
  intro i
  have hi : (σ i,i) ∈ graph τ := h ▸ mem_image_of_mem _ (mem_univ i)
  obtain ⟨j,_,e⟩ := mem_image.mp hi
  have eq : j = i := congrArg Prod.snd e
  subst j
  exact (congrArg Prod.fst e).symm

lemma full (π : Perm (Cell n)) (σ τ : Perm (Fin n))
    (h : ∀ i, (π (τ i,i)).1 = σ (π (τ i,i)).2) : placed π τ = graph σ := by
  apply eq_of_subset_of_card_le
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨_,mem_univ _,Prod.ext (h i).symm rfl⟩
  · have a : Function.Injective (fun i => π (τ i, i)) :=
      fun _ _ e => congrArg Prod.snd (π.injective e)
    unfold placed graph
    rw [card_image_of_injective _ a]
    exact card_image_le

-- Evaluation on a permutation support singles out one summand of the permanent.
lemma match_all {K : Type} [Field K] (a : Fin n → Fin n → K) (π : Perm (Cell n))
    (h : Matrix.permanent (Matrix.of fun j k : Fin n => (X (j,k) : MvPolynomial (Cell n) K)) =
      Matrix.det (Matrix.of fun j k : Fin n => C (a j k) * (X (π (j,k)) : MvPolynomial (Cell n) K))) :
    ∀ τ, ∃ σ, placed π τ = graph σ := by
  have onto (σ : Perm (Fin n)) : ∃ τ, placed π τ = graph σ := by
    let x : Cell n → K := fun p => if p.1 = σ p.2 then 1 else 0
    have e := congrArg (MvPolynomial.eval x) h
    simp only [Matrix.permanent, Matrix.det_apply', map_sum, map_prod, map_mul,
      Matrix.of_apply, eval_X, eval_C] at e
    have one (ρ : Perm (Fin n)) : ∏ i, x (ρ i, i) = if ρ = σ then 1 else 0 := by
      have equiv : (∀ i ∈ (univ : Finset (Fin n)), ρ i = σ i) ↔ ρ = σ :=
        ⟨fun w => Equiv.ext (fun i => w i (mem_univ i)), fun e _ _ => by rw [e]⟩
      simp only [x,Finset.prod_boole,equiv]
    simp_rw [one] at e
    rw [Finset.sum_ite_eq',ite_eq_left (mem_univ σ)] at e
    obtain ⟨τ,_,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_eq_of_ne e.symm (one_ne_zero : (1 : K) ≠ 0))
    refine ⟨τ, full π σ τ ?_⟩
    intro i
    have ht := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hne) i (mem_univ i)
    by_contra hn
    simp [x,hn] at ht
  choose g hg using onto
  have inj : Function.Injective g := by
    intro σ ρ e
    apply graph_inj
    rw [← hg σ, ← hg ρ, e]
  intro τ
  obtain ⟨σ,rfl⟩ := Finite.surjective_of_injective inj τ
  exact ⟨σ,hg σ⟩

end TermMatch

open TermMatch Finset in
theorem OG.S5e6e9bada64f19ecbe54df303bafa006 :
    ∀ (K : Type) [Field K] (n : ℕ) (a : Fin n → Fin n → K) (π : Equiv.Perm (Fin n × Fin n)), Matrix.permanent (Matrix.of fun j k : Fin n => (MvPolynomial.X (j, k) : MvPolynomial (Fin n × Fin n) K)) = Matrix.det (Matrix.of fun j k : Fin n => MvPolynomial.C (a j k) * (MvPolynomial.X (π (j, k)) : MvPolynomial (Fin n × Fin n) K)) → ∀ τ : Equiv.Perm (Fin n), ∃ σ : Equiv.Perm (Fin n), Finset.univ.image (fun j : Fin n => π (j, τ j)) = Finset.univ.image (fun j : Fin n => (j, σ j)) := by
  intro K _ n a π h τ
  obtain ⟨σ,e⟩ := match_all a π h τ.symm
  refine ⟨σ.symm, ?_⟩
  have lhs : univ.image (fun i => π (i,τ i)) = placed π τ.symm := by
    ext p
    simp only [placed,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨i,rfl⟩; exact ⟨τ i, by simp⟩
    · rintro ⟨i,rfl⟩; exact ⟨τ.symm i, by simp⟩
  rw [lhs,e]
  ext p
  simp only [graph,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨σ i, by simp⟩
  · rintro ⟨i,rfl⟩; exact ⟨σ.symm i, by simp⟩
