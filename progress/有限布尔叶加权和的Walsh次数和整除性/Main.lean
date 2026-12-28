import Mathlib

-- Formalized with Codex assistance.
private theorem walshFace :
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

theorem OG.Sa10ea43d25d58ac76ddfc3c6d7508e87 :
    ∀ (n d L : ℕ) (J : Fin L → Finset (Fin n)) (a : Fin L → Fin n → Bool) (w : Fin L → ℤ), d ≤ n → (∀ l, (J l).card ≤ d) → let F := fun x : Fin n → Bool => ∑ l : Fin L, if ∀ i ∈ J l, x i = a l i then w l else 0; ∀ S : Finset (Fin n), let H := ∑ x : Fin n → Bool, F x * (∏ i ∈ S, if x i then (-1 : ℤ) else 1); (d < S.card → H = 0) ∧ ((2 : ℤ) ^ (n - d) ∣ H) := by
  intro n d L J a w _ hsize F S H
  let char (x : Fin n → Bool) : ℤ := ∏ i ∈ S, if x i then (-1 : ℤ) else 1
  let c (l : Fin L) := if S ⊆ J l then (2 : ℤ) ^ (n - (J l).card) * char (a l) else 0
  have formula : H = ∑ l, w l * c l := by
    dsimp only [H, F]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    have hface := walshFace n S (J l) (a l)
    change (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool =>
      ∀ j ∈ J l, x j = a l j), char x) = c l at hface
    rw [← hface, Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [ite_mul, mul_ite, zero_mul, mul_zero, char]
  rw [formula]
  constructor
  · intro large
    apply Finset.sum_eq_zero
    intro l _
    have hs : ¬ S ⊆ J l := fun h => large.not_ge ((Finset.card_le_card h).trans (hsize l))
    simp [c, hs]
  · apply Finset.dvd_sum
    intro l _
    apply dvd_mul_of_dvd_right
    dsimp only [c]
    split
    · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.sub_le_sub_left (hsize l) n)) _
    · exact dvd_zero _
