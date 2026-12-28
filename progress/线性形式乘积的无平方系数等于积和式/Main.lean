import Mathlib

-- Formalized with Codex assistance.
theorem OG.S5869780465887fae6cd50e7eb394dce6 :
    ∀ (ι κ K : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [CommSemiring K]
     (M : Matrix κ ι K) (r : ι → κ), Function.Injective r →
     let P : MvPolynomial κ K := ∏ j, ∑ i, MvPolynomial.C (M i j) * MvPolynomial.X i
     (M.submatrix r id).permanent = P.coeff (∑ j, Finsupp.single (r j) 1) := by
  intro ι κ K _ _ _ _ _ M r hr P
  classical
  let degree (f : ι → κ) := ∑ j, Finsupp.single (f j) (1 : ℕ)
  have mono (f : ι → κ) (S : Finset ι) :
      (∏ j ∈ S, MvPolynomial.C (M (f j) j) * MvPolynomial.X (f j)) =
      MvPolynomial.monomial (∑ j ∈ S, Finsupp.single (f j) 1)
        (∏ j ∈ S, M (f j) j) := by
    induction S using Finset.induction_on with
    | empty => simp [MvPolynomial.monomial_zero']
    | @insert j S hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.prod_insert hj, ih,
        MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.monomial_mul_monomial]
  have recover (f : ι → κ) (he : degree f = degree r) :
      ∃ e : Equiv.Perm ι, (fun j => r (e j)) = f := by
    have covers (j : ι) : ∃ i, f i = r j := by
      by_contra! no
      have atj := congrArg (fun z : κ →₀ ℕ => z (r j)) he
      simp [degree, Finsupp.finsetSum_apply, Finsupp.single_apply, no, hr.eq_iff] at atj
    choose g hg using covers
    have inj : Function.Injective g := by
      intro i j h
      apply hr
      rw [← hg, ← hg, h]
    let e : Equiv.Perm ι := Equiv.ofBijective g
      ((Fintype.bijective_iff_injective_and_card g).mpr ⟨inj, rfl⟩)
    refine ⟨e.symm, ?_⟩
    funext j
    have eq : f (e (e.symm j)) = r (e.symm j) := hg (e.symm j)
    rw [e.apply_symm_apply] at eq
    exact eq.symm
  dsimp only [P, Matrix.permanent]
  rw [Fintype.prod_sum (κ := fun _ : ι => κ)
    (fun j i => MvPolynomial.C (M i j) * MvPolynomial.X i), MvPolynomial.coeff_sum]
  simp_rw [mono, MvPolynomial.coeff_monomial]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun (e : Equiv.Perm ι) _ => fun j => r (e j)) ?_ ?_ ?_ ?_
  · intro e _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.sum_comp e
      (fun j => Finsupp.single (r j) (1 : ℕ))⟩
  · intro e _ d _ h
    exact Equiv.ext fun j => hr (congrFun h j)
  · intro f hf
    obtain ⟨e,he⟩ := recover f (Finset.mem_filter.mp hf).2
    exact ⟨e, Finset.mem_univ _, he⟩
  · intro e _
    rfl
