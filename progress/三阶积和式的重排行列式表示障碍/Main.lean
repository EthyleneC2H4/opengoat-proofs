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

lemma coeffs {K : Type} [Field K] (a : Fin n → Fin n → K) (π : Perm (Cell n))
    (h : Matrix.permanent (Matrix.of fun j k : Fin n => (X (j,k) : MvPolynomial (Cell n) K)) =
      Matrix.det (Matrix.of fun j k : Fin n => C (a j k) * (X (π (j,k)) : MvPolynomial (Cell n) K))) :
    ∀ τ : Perm (Fin n), ((Equiv.Perm.sign τ : ℤ) : K) * (∏ i, a (τ i) i) = 1 := by
  intro τ
  obtain ⟨σ,hσ⟩ := match_all a π h τ
  let x : Cell n → K := fun p => if p.1 = σ p.2 then 1 else 0
  have e := congrArg (MvPolynomial.eval x) h
  simp only [Matrix.permanent, Matrix.det_apply', map_sum, map_prod, map_mul,
    Matrix.of_apply, eval_X, eval_C, map_intCast] at e
  have one (ρ : Perm (Fin n)) : ∏ i, x (ρ i, i) = if ρ = σ then 1 else 0 := by
    have equiv : (∀ i ∈ (univ : Finset (Fin n)), ρ i = σ i) ↔ ρ = σ :=
      ⟨fun w => Equiv.ext (fun i => w i (mem_univ i)), fun e _ _ => by rw [e]⟩
    simp only [x,Finset.prod_boole,equiv]
  simp_rw [one] at e
  rw [Finset.sum_ite_eq',ite_eq_left (mem_univ σ)] at e
  have supp (ρ : Perm (Fin n)) (i : Fin n) :
      x (π (ρ i,i)) = if ρ i = τ i then 1 else 0 := by
    have aiff : (π (ρ i,i)).1 = σ (π (ρ i,i)).2 ↔ ρ i = τ i := by
      have hm : (π (ρ i,i)).1 = σ (π (ρ i,i)).2 ↔ π (ρ i,i) ∈ graph σ := by
        have g (p : Cell n) : p.1 = σ p.2 ↔ p ∈ graph σ := by
          rcases p with ⟨r,c⟩
          simp [graph,eq_comm]
        exact g _
      rw [hm,← hσ]
      simp [placed,eq_comm]
    simp only [x,aiff]
  rw [Finset.sum_eq_single_of_mem τ (mem_univ τ)] at e
  · simpa [supp] using e.symm
  · intro ρ _ ne
    obtain ⟨i,hi⟩ : ∃ i, ρ i ≠ τ i := by
      by_contra! hf
      exact ne (Equiv.ext hf)
    rw [Finset.prod_eq_zero (mem_univ i) (by simp [supp,hi]),mul_zero]

end TermMatch

open TermMatch Equiv in
theorem OG.Saa73ce5fc3297c445f4f907cf167ec17 :
    ∀ (K : Type) [Field K], (2 : K) ≠ 0 → ∀ (a : Fin 3 → Fin 3 → K) (π : Equiv.Perm (Fin 3 × Fin 3)), Matrix.permanent (Matrix.of fun j k : Fin 3 => (MvPolynomial.X (j, k) : MvPolynomial (Fin 3 × Fin 3) K)) ≠ Matrix.det (Matrix.of fun j k : Fin 3 => MvPolynomial.C (a j k) * (MvPolynomial.X (π (j, k)) : MvPolynomial (Fin 3 × Fin 3) K)) := by
  intro K _ ht a π h
  have f := coeffs a π h
  let s : Perm (Fin 3) := Equiv.swap 0 1
  let t : Perm (Fin 3) := Equiv.swap 1 2
  let u : Perm (Fin 3) := Equiv.swap 0 2
  let d (σ : Perm (Fin 3)) := ((Perm.sign σ : ℤ) : K) * ∏ i, a (σ i) i
  have bad : d 1 * d (s*t) * d (t*s) = -(d s * d t * d u) := by
    simp [d,s,t,u, Fin.prod_univ_three,Equiv.swap_apply_def]
    ring
  have one : ∀ σ, d σ = 1 := f
  simp only [one, mul_one] at bad
  exact ht (by linear_combination bad)
