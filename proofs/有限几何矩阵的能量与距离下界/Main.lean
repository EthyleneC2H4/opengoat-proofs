import Mathlib
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
private def M : List ℕ := [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
private def J (i : Fin 24) (j : Fin 30) : ℤ :=
  if (M.getD i.succ.val 0).testBit j.val = false then 5 else -3
private def w (j : Fin 30) : ℤ := if j ∈ ({2,4,7,8,12,19,23,24,28} : Finset (Fin 30)) then 1 else 0
private theorem diagInt : ∀ i k : Fin 24,
    (∑ j, J i j * J k j) = (if i = k then 320 else 0) + 334 := by
  decide +kernel
private theorem wInt : (∑ j, w j ^ 2) = 9 := by decide +kernel
private theorem normInt : (∑ i, ((∑ j, J i j * w j) - 30)^2) = 1704 := by
  decide +kernel


-- Formalized with Codex assistance.
theorem OG.S3acc0f9a8c417c133eda1846561a1b87 :
    let M : List ℕ := [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688]; let z : Fin 25 → Fin 30 → Prop := fun i j => (M.getD i.val 0).testBit j.val = false; let a : Finset (Fin 25) × Finset (Fin 30) := ({0, 1, 5, 6, 13, 23}, {2, 4, 7, 8, 12, 19, 23, 24, 28}); let H := fun (i : Fin 24) (j : Fin 30) => if z i.succ j then (5 : ℝ) else -3; let b := fun j : Fin 30 => if j ∈ a.2 then (1 : ℝ) else 0; (∑ i, ∑ j, (H i j)^2) = 15696 ∧ ∀ x : Fin 24 → ℝ, (∑ i, (x i)^2) = 1 → let y := fun j => ∑ i, x i * H i j; 320 ≤ (∑ j, (y j)^2) ∧ ∀ c : ℝ, 40 ≤ ∑ j, (y j - c * b j)^2 := by
  intro masks z a H b
  -- Transfer three finite certificates to the real numbers.
  have hJ (i j) : (J i j : ℝ) = H i j := by
    unfold J H z
    change (↑(if (M.getD i.succ.val 0).testBit j.val = false then (5 : ℤ) else -3) : ℝ) =
      if (M.getD i.succ.val 0).testBit j.val = false then 5 else -3
    split <;> norm_num
  have hw (j) : (w j : ℝ) = b j := by
    change (↑(if j ∈ ({2,4,7,8,12,19,23,24,28} : Finset (Fin 30)) then (1 : ℤ) else 0) : ℝ) =
      if j ∈ ({2,4,7,8,12,19,23,24,28} : Finset (Fin 30)) then 1 else 0
    split <;> norm_num
  have gram (i k) : (∑ j, H i j * H k j) = (if i = k then (320 : ℝ) else 0) + 334 := by
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_ite, Int.cast_zero,
      Int.cast_ofNat, hJ] using congrArg (fun t : ℤ => (t : ℝ)) (diagInt i k)
  have wnorm : (∑ j, (b j)^2) = 9 := by
    simpa only [Int.cast_sum, Int.cast_pow, Int.cast_ofNat, hw] using
      congrArg (fun t : ℤ => (t : ℝ)) wInt
  let p := fun i => (∑ j, H i j * b j) - 30
  have pnorm : (∑ i, (p i)^2) = 1704 := by
    dsimp only [p]
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_ofNat, hJ, hw]
      using congrArg (fun t : ℤ => (t : ℝ)) normInt
  constructor
  · have f (i) : (∑ j, (H i j)^2) = 654 := by
      simp only [sq, gram, ite_true]
      norm_num
    simp [f]
    norm_num
  intro x unit y
  let s := ∑ i, x i
  have energy : (∑ j, y j ^ 2) = 320 + 334 * s^2 := by
    calc
      _ = ∑ i, ∑ k, (x i * x k) * (∑ j, H i j * H k j) := by
        dsimp only [y]
        simp_rw [sq, Finset.sum_mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = ∑ i, (x i)^2 * 320 + (∑ i, x i * s) * 334 := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp_rw [gram, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        unfold s
        ring
      _ = _ := by
        rw [← Finset.sum_mul, unit, ← Finset.sum_mul]
        unfold s
        ring
  refine ⟨by nlinarith [sq_nonneg s], ?_⟩
  intro c
  let u := ∑ i, x i * p i
  have corr : (∑ j, y j * b j) = u + 30 * s := by
    dsimp only [y, u, s, p]
    simp_rw [Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_comm, Finset.mul_sum]
    simp_rw [Finset.mul_sum, mul_assoc]
    ring
  have shift : (∑ j, (y j - c * b j)^2) =
      320 + 334*s^2 - 2*c*(u+30*s) + c^2*9 := by
    rw [← energy, ← corr, ← wnorm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have residual : 0 ≤ 280^2 - 2*280*c*u + c^2*1704 := by
    have eq : (∑ i, (280*x i - c*p i)^2) =
        280^2 * (∑ i, x i^2) - 2*280*c*(∑ i, x i*p i) + c^2 * (∑ i, p i^2) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [unit,pnorm,mul_one] at eq
    rw [← show (∑ i, (280*x i - c*p i)^2) = 280^2 - 2*280*c*u + c^2*1704 from eq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [shift]
  nlinarith only [residual, sq_nonneg (334*s - 30*c), sq_nonneg c]
