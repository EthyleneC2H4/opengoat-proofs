import Mathlib

-- Formalized with Codex assistance.
theorem OG.S31cc32b18c90d0590037fcd49ce8910e :
    ∀ n : ℕ, let V := Fin n → ℚ; ∀ (D K : Module.End ℚ V) (x b : V) (p t : V →ₗ[ℚ] ℚ) (a h : ℕ), h ∣ a + 1 → (∀ z : V, K z = D z - p z • b) → let G := fun i : ℕ => D ^ (a + h*i); let step := fun (z : V) (i : ℕ) => K (G i z); let read := fun (z : V) (j : ℕ) => t (G j z); (∀ i < n, ∀ j < n, read (step x i) j = 0) → (∀ i < n, ∀ k < n, ∀ j < n, read (step (step x i) k) j = 0) → ∀ w : List ℕ, w ≠ [] → ∀ j, read (w.foldl step x) j = 0 := by
  intro n V D K x b p t a h divh upd G step read one two
  have extend (z : V) (q : V →ₗ[ℚ] ℚ) (small : ∀ i < n, q (G i z) = 0) :
      ∀ i, q (G i z) = 0 := by
    let T : Module.End ℚ V := D ^ h
    have deg : T.charpoly.natDegree = n := by
      rw [LinearMap.charpoly_natDegree]
      exact (Module.finrank_pi ℚ).trans (Fintype.card_fin n)
    have ch := T.aeval_self_charpoly
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ,
      T.charpoly_monic.coeff_natDegree, one_smul, deg] at ch
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hi : i < n
      · exact small i hi
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
      have ev (j : ℕ) : (D ^ a) ((T ^ j) ((T ^ m) z)) = G (j+m) z := by
        dsimp only [G, T]
        rw [pow_add D a, pow_mul D h, pow_add (D ^ h)]
        rfl
      have eq := congrArg (fun B : Module.End ℚ V => q ((D ^ a) (B ((T ^ m) z)))) ch
      simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.zero_apply, map_zero, map_add, map_sum, map_smul, ev] at eq
      rw [Finset.sum_eq_zero, zero_add] at eq
      · exact eq
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [ih (j+m) (by omega), smul_zero]
  have first (i j : ℕ) : read (step x i) j = 0 := by
    apply extend x ((t.comp (G j)).comp K) _ i
    intro u hu
    exact extend (step x u) t (one u hu) j
  have second (i k j : ℕ) : read (step (step x i) k) j = 0 := by
    apply extend x ((((t.comp (G j)).comp K).comp (G k)).comp K) _ i
    intro u hu
    apply extend (step x u) ((t.comp (G j)).comp K) _ k
    intro v hv
    exact extend (step (step x u) v) t (two u hu v hv) j
  obtain ⟨r, hr⟩ := divh
  have evolve (q : V →ₗ[ℚ] ℚ) (z : V) (i j : ℕ) :
      q (G j (step z i)) = q (G (j + r + i) z) - p (G i z) * q (G j b) := by
    have shift : G j (D (G i z)) = G (j + r + i) z := by
      have he : a + h * (j + r + i) = (a + h*j) + (1 + (a + h*i)) := by
        rw [Nat.mul_add, Nat.mul_add, ← hr]
        omega
      dsimp only [G]
      rw [he, pow_add D (a+h*j), pow_add D 1, pow_one]
      rfl
    dsimp only [step]
    rw [upd, map_sub, shift, map_smul, map_sub, map_smul, smul_eq_mul]
  let stable (z : V) := (∀ j, t (G j z) = 0) ∧
    ((∃ j, t (G j b) ≠ 0) → ∀ k, p (G k z) = 0)
  have start (i : ℕ) : stable (step x i) := by
    refine ⟨first i, ?_⟩
    rintro ⟨j, hj⟩ k
    have eq := second i k j
    dsimp only [read] at eq
    rw [evolve, show t (G (j+r+k) (step x i)) = 0 from first i _, zero_sub,
      neg_eq_zero, mul_eq_zero] at eq
    exact eq.resolve_right hj
  have advance (z : V) (hz : stable z) (i : ℕ) : stable (step z i) := by
    constructor
    · intro j
      rw [evolve, hz.1]
      by_cases hb : t (G j b) = 0
      · rw [hb, mul_zero, sub_zero]
      · rw [hz.2 ⟨j, hb⟩ i, zero_mul, sub_zero]
    · intro hb j
      rw [evolve, hz.2 hb, hz.2 hb, zero_mul, sub_zero]
  have preserve (w : List ℕ) (z : V) (hz : stable z) : stable (w.foldl step z) := by
    induction w generalizing z with
    | nil => exact hz
    | cons i w ih => exact ih _ (advance z hz i)
  rintro (_ | ⟨i, w⟩) hn
  · exact (hn rfl).elim
  · exact (preserve w _ (start i)).1
