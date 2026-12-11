import Mathlib

namespace OG

-- Formalized with Codex assistance.
private theorem square_le_power_of_two {n : ℕ} (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  have bound : ∀ k : ℕ, (k + 4) ^ 2 ≤ (2 : ℕ) ^ (k + 4) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      have expansion : 2 * (k + 4) ^ 2 = (k + 1 + 4) ^ 2 + (k ^ 2 + 6 * k + 7) := by
        ring
      calc
        (k + 1 + 4) ^ 2 ≤ 2 * (k + 4) ^ 2 := by
          rw [expansion]
          exact Nat.le_add_right _ _
        _ ≤ 2 * 2 ^ (k + 4) := Nat.mul_le_mul_left _ ih
        _ = 2 ^ (k + 1 + 4) := by
          rw [show k + 1 + 4 = (k + 4) + 1 by omega, pow_succ (2 : ℕ) (k + 4), Nat.mul_comm]
  simpa only [Nat.sub_add_cancel hn] using bound (n - 4)

private theorem power_le_factorial_mul_four_power (s : ℕ) :
    s ^ s ≤ s.factorial * 4 ^ s := by
  calc
    s ^ s ≤ (s + 1) ^ s := Nat.pow_le_pow_left (Nat.le_succ s) s
    _ ≤ (s + 1).ascFactorial s := Nat.pow_succ_le_ascFactorial (s + 1) s
    _ = s.factorial * (s + s).choose s := Nat.ascFactorial_eq_factorial_mul_choose s s
    _ ≤ s.factorial * (2 * s + 1).choose s :=
      Nat.mul_le_mul_left _ (Nat.choose_le_choose s (by omega))
    _ ≤ s.factorial * 4 ^ s := Nat.mul_le_mul_left _ (Nat.choose_middle_le_pow s)

theorem S74dc9849a6d9ef36574064cf066405ef :
    ∀ (c : ℕ), 1 < c → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ s : ℕ,
      c * n * s ≤ (c - 1) * 2 ^ n → (16 * (n + s) ^ 2) ^ s < Nat.factorial s * 2 ^ (2 ^ n) := by
  intro c hc
  refine ⟨8 * c + 4, ?_⟩
  intro n hn s hsize
  by_cases hs0 : s = 0
  · subst s
    simpa using (Nat.one_lt_pow (n := 2 ^ n) (a := 2) (by positivity) (by decide))
  have hs1 : 1 ≤ s := by omega
  have hc1 : 1 ≤ c := by omega
  have margin : 8 * (c - 1) < n := by
    have h : 8 * (c - 1) ≤ 8 * c := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    omega
  have gap : (c - 1) * (n + 8) < c * n := calc
    (c - 1) * (n + 8) = (c - 1) * n + 8 * (c - 1) := by ring
    _ < (c - 1) * n + n := Nat.add_lt_add_left margin _
    _ = ((c - 1) + 1) * n := by ring
    _ = c * n := by rw [Nat.sub_add_cancel hc1]
  have scaled : (c * n) * ((n + 8) * s) < (c * n) * 2 ^ n := calc
    (c * n) * ((n + 8) * s) = (n + 8) * (c * n * s) := by ring
    _ ≤ (n + 8) * ((c - 1) * 2 ^ n) := Nat.mul_le_mul_left _ hsize
    _ = ((c - 1) * (n + 8)) * 2 ^ n := by ring
    _ < (c * n) * 2 ^ n := Nat.mul_lt_mul_of_pos_right gap (by positivity)
  have exponent : (n + 8) * s < 2 ^ n :=
    lt_of_not_ge fun h => (not_lt_of_ge (Nat.mul_le_mul_left _ h)) scaled
  have selfBound : s ≤ (n + 8) * s := by
    simpa only [one_mul] using Nat.mul_le_mul_right s (show 1 ≤ n + 8 by omega)
  have hsBound : s ≤ 2 ^ n := selfBound.trans exponent.le
  have hnSquare : n ^ 2 ≤ 2 ^ n * s :=
    (square_le_power_of_two (by omega : 4 ≤ n)).trans
      (by simpa using Nat.mul_le_mul_left (2 ^ n) hs1)
  have hsSquare : s ^ 2 ≤ 2 ^ n * s := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ hsBound
  have sumSquares : (n + s) ^ 2 ≤ 2 * (n ^ 2 + s ^ 2) := by
    zify
    nlinarith only [sq_nonneg ((n : ℤ) - (s : ℤ))]
  have baseBound : 16 * (n + s) ^ 2 ≤ 2 ^ (n + 6) * s := calc
    _ ≤ 16 * (2 * (n ^ 2 + s ^ 2)) := Nat.mul_le_mul_left _ sumSquares
    _ ≤ 16 * (2 * (2 ^ n * s + 2 ^ n * s)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add hnSquare hsSquare))
    _ = _ := by
      rw [pow_add]
      norm_num <;> ring
  have powerFour : (2 : ℕ) ^ (n + 6) * 4 = 2 ^ (n + 8) := by
    rw [show n + 8 = (n + 6) + 2 by omega, pow_add (2 : ℕ) (n + 6) 2] <;> norm_num
  calc
    _ ≤ (2 ^ (n + 6) * s) ^ s := Nat.pow_le_pow_left baseBound _
    _ = (2 ^ (n + 6)) ^ s * s ^ s := by rw [mul_pow]
    _ ≤ (2 ^ (n + 6)) ^ s * (s.factorial * 4 ^ s) :=
      Nat.mul_le_mul_left _ (power_le_factorial_mul_four_power s)
    _ = s.factorial * ((2 ^ (n + 6) * 4) ^ s) := by rw [mul_pow]; ac_rfl
    _ = s.factorial * 2 ^ ((n + 8) * s) := by rw [powerFour, pow_mul]
    _ < _ := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide : 1 < 2) exponent)
      (Nat.factorial_pos s)

end OG
