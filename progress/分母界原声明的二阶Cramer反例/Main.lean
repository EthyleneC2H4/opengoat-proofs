import Mathlib
open scoped BigOperators

private def M : Fin 2 → Fin 2 → ℤ := ![![1, 1], ![1, -1]]
private def b : Fin 2 → ℤ := ![1, 0]
private def a : Fin 2 → ℚ := ![1/2, 1/2]

example : ¬ (∀ (r B : ℕ) (A : Fin r → Fin r → ℤ) (b : Fin r → ℤ) (a : Fin r → ℚ), 1 ≤ B → (∀ x i, |A x i| ≤ (B : ℤ)) → (∀ x, |b x| ≤ 1) → (∀ v : Fin r → ℚ, (∀ x, (∑ i, v i * A x i) = 0) → ∀ i, v i = 0) → (∀ x, (∑ i, a i * A x i) = b x) → let H := (∏ i : Fin r, i.val + 1) * B^r; ∃ (D : ℕ) (z : Fin r → ℤ), 0 < D ∧ D ≤ H ∧ ∀ i, |z i| ≤ (H : ℤ) ∧ a i = (z i : ℚ) / D) := by
  intro h
  have hb : ∀ x, |b x| ≤ 1 := by decide
  have hM : ∀ x i, |M x i| ≤ (1 : ℤ) := by decide
  have independent (v : Fin 2 → ℚ)
      (hv : ∀ x, (∑ i, v i * M x i) = 0) : ∀ i, v i = 0 := by
    have h0 := hv 0
    have h1 := hv 1
    norm_num [Fin.sum_univ_two, M] at h0 h1
    intro i
    fin_cases i
    · change v 0 = 0
      linarith
    · change v 1 = 0
      linarith
  have solution : ∀ x, (∑ i, a i * M x i) = b x := by
    rw [Fin.forall_fin_two]
    constructor <;> norm_num [Fin.sum_univ_two, a, b, M]
  obtain ⟨D,z,hDp,hD,hz⟩ := h 2 1 M b a (by omega) hM hb independent solution
  have parsedBound : ((∏ i : Fin 2, i.val + 1) * 1^2 : ℕ) = 1 := by decide
  rw [parsedBound] at hD
  have hOne : D = 1 := by omega
  obtain ⟨hZn, hEq⟩ := hz 0
  rw [parsedBound] at hZn
  have hZrange := abs_le.mp hZn
  have cases : z 0 = -1 ∨ z 0 = 0 ∨ z 0 = 1 := by omega
  rcases cases with c | c | c <;> norm_num [a, hOne, c] at hEq
