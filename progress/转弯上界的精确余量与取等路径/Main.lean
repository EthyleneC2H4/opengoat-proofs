import Mathlib

-- Codex-assisted local strengthening of 0dab92e9694c.
-- No Boolean bound on b is needed for the inequality.
namespace R12

theorem turn_bound (n : ℕ) (v t b : ℕ → ℕ) (hv : v 0 = b 0) (ht : t 0 = 0)
    (step : ∀ i, i < n → v (i+1) = v i + b (i+1) ∧
      t (i+1) = t i + (if b i = b (i+1) then 0 else 1)) :
    t n + b n + b 0 ≤ 2 * v n := by
  have h (i : ℕ) (hi : i ≤ n) : t i + b i + b 0 ≤ 2 * v i := by
    induction i with
    | zero => rw [hv,ht]; omega
    | succ i ih =>
      have prev := ih (by omega)
      obtain ⟨a,c⟩ := step i hi
      rw [a,c]
      split <;> omega
  exact h n le_rfl

-- For zero-one indicators the slack counts both endpoints and each
-- adjacent pair of vertical steps, the latter with multiplicity two.
theorem turn_identity (n : ℕ) (v t b : ℕ → ℕ) (hv : v 0 = b 0) (ht : t 0 = 0)
    (bit : ∀ i, i ≤ n → b i ≤ 1)
    (step : ∀ i, i < n → v (i+1) = v i + b (i+1) ∧
      t (i+1) = t i + (if b i = b (i+1) then 0 else 1)) :
    t n + b n + b 0 + 2 * (∑ i ∈ Finset.range n, b i * b (i+1)) = 2 * v n := by
  have h (j : ℕ) (hj : j ≤ n) :
      t j + b j + b 0 + 2 * (∑ i ∈ Finset.range j, b i * b (i+1)) = 2 * v j := by
    induction j with
    | zero => simp [hv,ht]; omega
    | succ j ih =>
      have prev := ih (by omega)
      have h1 := bit j (by omega)
      have h2 := bit (j+1) hj
      obtain ⟨a,c⟩ := step j hj
      rw [Finset.sum_range_succ,a,c]
      have cost : (if b j = b (j+1) then 0 else 1) + 2*(b j*b (j+1)) = b j+b (j+1) := by
        rcases (show b j = 0 ∨ b j = 1 from by omega) with hx | hx <;>
          rcases (show b (j+1) = 0 ∨ b (j+1) = 1 from by omega) with hy | hy <;> simp [hx,hy]
      omega
  exact h n le_rfl

-- An alternating route starting and ending horizontally gives equality.
theorem sharp (k : ℕ) :
    ∃ v t b : ℕ → ℕ, v 0 = b 0 ∧ t 0 = 0 ∧
      (∀ i, b i ≤ 1) ∧
      (∀ i, v (i+1) = v i + b (i+1) ∧
        t (i+1) = t i + (if b i = b (i+1) then 0 else 1)) ∧
      v (2*k) = k ∧ t (2*k) = 2*k ∧ b (2*k) = 0 := by
  refine ⟨fun i => (i+1)/2, fun i => i, fun i => i%2, rfl, rfl,
    fun i => by dsimp; omega, ?_, by dsimp; omega, rfl, by dsimp; omega⟩
  intro i
  dsimp
  split <;> omega
-- For every prefix length n, the concrete alternating route attains the
-- exact bound including the final bit, even when the last step is vertical.
theorem sharpAll (n : ℕ) :
    ∃ v t b : ℕ → ℕ, v 0 = b 0 ∧ t 0 = 0 ∧
      (∀ i, b i ≤ 1) ∧
      (∀ i, v (i+1) = v i + b (i+1) ∧
        t (i+1) = t i + (if b i = b (i+1) then 0 else 1)) ∧
      t n = n ∧ t n + b n = 2 * v n := by
  refine ⟨fun i => (i+1)/2, fun i => i, fun i => i%2, rfl, rfl,
    fun i => by dsimp; omega, ?_, rfl, by dsimp; omega⟩
  intro i
  dsimp
  split <;> omega

end R12
