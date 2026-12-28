import Mathlib

-- Formalized with Codex assistance.
theorem OG.Sc2446e23a9061d5b36490269a33f1f1d :
    ∀ (n : ℕ) (S J : Finset (Fin n)) (a : Fin n → Bool), let chi := fun x : Fin n → Bool => ∏ i ∈ S, if x i then (-1 : ℤ) else 1; (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ∀ j ∈ J, x j = a j), chi x) = if S ⊆ J then (2 : ℤ) ^ (n - J.card) * chi a else 0 := by
  intro n S J a chi
  let f (i : Fin n) (b : Bool) : ℤ :=
    (if i ∈ J then (if b = a i then 1 else 0) else 1) *
    (if i ∈ S then (if b then -1 else 1) else 1)
  have each (x : Fin n → Bool) :
      (∏ i, f i (x i)) = if ∀ j ∈ J, x j = a j then chi x else 0 := by
    dsimp only [f]
    rw [Finset.prod_mul_distrib, Fintype.prod_ite_mem J, Fintype.prod_ite_mem S,
      Finset.prod_boole, ite_mul, one_mul, zero_mul]
    by_cases hx : ∀ i ∈ J, x i = a i <;> simp [hx, chi]
  rw [Finset.sum_filter]
  simp_rw [← each]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool) f]
  by_cases h : S ⊆ J
  · rw [ite_eq_left h]
    have factor (i : Fin n) :
        (∑ b, f i b) = (if i ∈ Jᶜ then (2 : ℤ) else 1) *
          (if i ∈ S then (if a i then (-1 : ℤ) else 1) else 1) := by
      rw [Fintype.sum_bool]
      by_cases hi : i ∈ J
      · cases ha : a i <;> simp [f, hi, ha]
      · have hs : i ∉ S := fun hx => hi (h hx)
        norm_num [f, hi, hs]
    simp_rw [factor]
    rw [Finset.prod_mul_distrib, Fintype.prod_ite_mem Jᶜ, Fintype.prod_ite_mem S,
      Finset.prod_const, Finset.card_compl, Fintype.card_fin]
  · rw [ite_eq_right h]
    obtain ⟨i, hs, hj⟩ := Finset.not_subset.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [f, hs, hj]
