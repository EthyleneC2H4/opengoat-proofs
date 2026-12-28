import Mathlib

-- Formalized with Codex assistance.
theorem OG.S155bd1a218644998b8942f8e192800bd :
    ∀ (X : Type) [Fintype X] (D : X → X → ℝ) (M : ℝ),
      (∀ i j, 0 ≤ D i j) → 0 ≤ M →
      (∀ (s : ℝ) (a b : X → ℝ), 0 ≤ s → (∀ i, 0 ≤ a i) → (∀ j, 0 ≤ b j) →
        (∀ i j, a i * b j ≤ s * D i j) → (∑ i, a i) * (∑ j, b j) ≤ s * M) →
      ∀ (n : ℕ) (t : ℝ) (u v : (Fin n → X) → ℝ), 0 ≤ t →
      (∀ i, 0 ≤ u i) → (∀ j, 0 ≤ v j) →
      (∀ i j, u i * v j ≤ t * ∏ k, D (i k) (j k)) →
      (∑ i, u i) * (∑ j, v j) ≤ t * M ^ n := by
  intro X _ D M dpos mpos one n
  classical
  induction n with
  | zero =>
    intro t u v ht hu hv h
    simpa using h default default
  | succ n ih =>
    intro t u v ht hu hv h
    let e := Fin.consEquiv (fun _ : Fin (n+1) => X)
    let a := fun i => ∑ z, u (e (i,z))
    let b := fun j => ∑ z, v (e (j,z))
    rw [← e.sum_comp u, ← e.sum_comp v, Fintype.sum_prod_type, Fintype.sum_prod_type, pow_succ, ← mul_assoc]
    apply one (t * M^n) a b (mul_nonneg ht (pow_nonneg mpos _))
      (fun i => Finset.sum_nonneg (fun _ _ => hu _))
      (fun j => Finset.sum_nonneg (fun _ _ => hv _))
    intro i j
    rw [mul_right_comm]
    apply ih (t * D i j) (fun z => u (e (i,z))) (fun z => v (e (j,z)))
      (mul_nonneg ht (dpos i j)) (fun _ => hu _) (fun _ => hv _)
    intro z w
    have pair := h (e (i,z)) (e (j,w))
    rw [Fin.prod_univ_succ, ← mul_assoc] at pair
    simpa [e,Fin.consEquiv] using pair
