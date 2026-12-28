import Mathlib

-- Incidence and parity argument, formalized with Codex assistance.
set_option maxRecDepth 8192
set_option maxHeartbeats 380000
open Finset
namespace GridBound
abbrev P := Fin 25
abbrev L := Fin 30
private def M : List ℕ := [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
private def b (i : P) (j : L) : ℕ := if (M.getD i.val 0).testBit j.val then 1 else 0
private theorem rows : ∀ i : P, ∑ j, b i j = 6 := by decide +kernel
private theorem cols : ∀ j : L, ∑ i, b i j = 5 := by decide +kernel
private theorem pairs : ∀ i k : P, (∑ j, b i j * b k j) = 1 + if i = k then 5 else 0 := by decide +kernel
private theorem dual : ∀ j l : L, (∑ i, b i j * b i l) ≤ 1 + if j = l then 4 else 0 := by decide +kernel
private def t (S : Finset P) (j : L) := ∑ i ∈ S, b i j
private def u (T : Finset L) (i : P) := ∑ j ∈ T, b i j
private theorem pencil (S : Finset P) (i : P) :
    ∑ j, b i j * t S j = S.card + if i ∈ S then 5 else 0 := by
  simp only [t, mul_sum]
  rw [sum_comm]
  simp [pairs, sum_add_distrib]
private theorem t1 (S : Finset P) : ∑ j, t S j = 6 * S.card := by
  unfold t
  rw [sum_comm]
  simp [rows, Nat.mul_comm]
private theorem t2 (S : Finset P) :
    ∑ j, t S j * t S j = S.card*S.card + 5*S.card := by
  conv_lhs => arg 2; ext j; lhs; unfold t
  simp only [sum_mul]
  rw [sum_comm]
  simp [pencil, sum_add_distrib, Nat.mul_comm 5]
private theorem u1 (T : Finset L) : ∑ i, u T i = 5 * T.card := by
  unfold u
  rw [sum_comm]
  simp [cols, Nat.mul_comm]
private theorem u2 (T : Finset L) :
    ∑ i, u T i * u T i ≤ T.card*T.card + 4*T.card := by
  unfold u
  simp only [sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ j ∈ T, ∑ l ∈ T, (1 + if j = l then 4 else 0) := by
      apply sum_le_sum
      intro j _
      rw [sum_comm]
      exact sum_le_sum fun l _ => dual j l
    _ = _ := by simp [sum_add_distrib, Nat.mul_comm 4]
private theorem sectionSum {α : Type} [Fintype α] [DecidableEq α] (S : Finset α)
    (f : α → ℕ) :
    (∑ i : α, if i ∈ S then f i else 0) = ∑ i ∈ S, f i := by
  rw [← sum_filter]
  simp
private theorem par (S : Finset P) (i : P) :
    u (univ.filter (fun j => t S j % 2 = 1)) i % 2 =
    (S.card + if i ∈ S then 5 else 0) % 2 := by
  rw [← pencil]
  unfold u
  rw [sum_filter]
  apply Nat.ModEq.sum
  intro j _
  split
  · rename_i h
    change _ % 2 = _ % 2
    rw [Nat.mul_mod, h, Nat.mul_one, Nat.mod_mod]
  · rename_i h
    have hz : t S j % 2 = 0 := by omega
    change _ % 2 = _ % 2
    rw [Nat.mul_mod, hz, Nat.mul_zero]
private theorem multi (n a : ℕ) : (2*a+1)*n ≤ n*n + a*(a+1) := by
  rcases le_or_gt n a with h|h
  · nlinarith
  · have hh : a+1 ≤ n := h
    nlinarith
private def bit (n : ℕ) : ℕ := if n%2 = 1 then 1 else 0
private theorem pt (n : ℕ) (hn : n ≤ 5) :
    5*bit n + 13*n ≤ n*bit n + 3*(n*n) + 14 ∧
    bit n+4*n ≤ n*n+4 ∧
    2*(n*bit n)+4*n ≤ 5*bit n+n*n+4 ∧
    3*bit n+5*n ≤ n*bit n + n*n+6 := by
  interval_cases n <;> decide
private theorem bound (r c : ℕ) (hr : r ≤ 25) (hc : c ≤ 30)
    (rowsum : ∀ a : ℕ, (2*a+1)*(6*r) + a*(a+1)*c ≤ r*r + 5*r + a*(a+1)*30)
    (colsum : 3*(5*c) + 2*r ≤ c*c + 4*c + 2*25)
    (odd : r%2 = 1 → 25 + 13*(6*r) + 14*c ≤ r + 3*(r*r+5*r) + 14*30)
    (even : r = 8 → c < 7) :
    3*(r*c)+13*r+10*c ≤ 330 := by
  have check : ∀ x : Fin 26, ∀ y : Fin 31,
      (∀ a : Fin 6, (2*a.val+1)*(6*x.val) + a.val*(a.val+1)*y.val ≤
        x.val*x.val + 5*x.val + a.val*(a.val+1)*30) →
      3*(5*y.val) + 2*x.val ≤ y.val*y.val + 4*y.val + 2*25 →
      (x.val%2 = 1 → 25 + 13*(6*x.val) + 14*y.val ≤ x.val + 3*(x.val*x.val + 5*x.val) + 14*30) →
      (x.val = 8 → y.val < 7) →
      3*(x.val*y.val)+13*x.val+10*y.val ≤ 330 := by decide +kernel
  exact check ⟨r,by omega⟩ ⟨c,by omega⟩ (fun a => rowsum a.val) colsum odd even
private def mark {α : Type} [DecidableEq α] (S : Finset α) (i : α) := if i ∈ S then 1 else 0
private theorem total {α : Type} [Fintype α] [DecidableEq α] (S : Finset α) :
    ∑ i, mark S i = S.card := by simp [mark]
private theorem main (S : Finset P) (T : Finset L)
    (miss : ∀ i ∈ S, ∀ j ∈ T, b i j = 0) :
    3*(S.card*T.card) + 13*S.card + 10*T.card ≤ 330 := by
  have zero (j : L) (hj : j ∈ T) : t S j = 0 := sum_eq_zero fun i hi => miss i hi j hj
  have small (j : L) : t S j ≤ 5 := by
    rw [← cols j]
    exact sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  let O : Finset L := univ.filter fun j => t S j % 2 = 1
  have num : ∑ j, bit (t S j) = O.card := by simp [bit, O]
  have inc : ∑ j, t S j * bit (t S j) = ∑ i ∈ S, u O i := by
    unfold u
    rw [sum_comm]
    change _ = ∑ j ∈ O, t S j
    unfold O
    rw [sum_filter]
    apply sum_congr rfl
    intro j _
    simp [bit]
  have pp (i : P) : u O i % 2 = (S.card + if i ∈ S then 5 else 0) % 2 := par S i
  apply bound S.card T.card (by simpa [P] using card_le_univ S) (by simpa [L] using card_le_univ T)
  · intro a
    have hh (j : L) : (2*a+1)*t S j + a*(a+1)*mark T j ≤ t S j*t S j + a*(a+1) := by
      by_cases hj : j ∈ T
      · simp [mark, hj, zero _ hj]
      · simpa [mark,hj] using multi (t S j) a
    have z := sum_le_sum (s := univ) fun j _ => hh j
    simp only [sum_add_distrib, ← mul_sum, total, t1, t2, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul] at z
    convert z using 1
    ring
  · have hh (i : P) : 3*u T i + 2*mark S i ≤ u T i*u T i + 2 := by
      by_cases hi : i ∈ S
      · have hu : u T i = 0 := sum_eq_zero fun j hj => miss i hi j hj
        simp [mark,hi,hu]
      · simpa [mark,hi] using multi (u T i) 1
    have z := sum_le_sum (s := univ) fun i _ => hh i
    simp only [sum_add_distrib, ← mul_sum, total, u1, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul] at z
    have z2 := u2 T
    omega
  · intro ho
    have hh (i : P) :
        1 + (if i ∈ S then u O i else 0) ≤ mark S i + u O i := by
      have z := pp i
      by_cases h : i ∈ S
      · simp [mark,h]
      · simp [mark,h] at z ⊢
        omega
    have hz (j : L) : 5*bit (t S j) + 13*t S j + 14*mark T j ≤
        t S j * bit (t S j) + 3*(t S j*t S j) + 14 := by
      by_cases h : j ∈ T
      · simp [mark,h,zero j h,bit]
      · simpa [mark,h] using (pt _ (small j)).1
    have z := sum_le_sum (s := univ) fun i _ => hh i
    have y := sum_le_sum (s := univ) fun j _ => hz j
    simp only [sum_add_distrib, ← mul_sum, total, u1, t1, t2, num, inc, sectionSum,
      sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at y z
    omega
  · intro he
    have hz (j : L) :
        bit (t S j)+4*t S j + 4*mark T j ≤ t S j*t S j+4 ∧
        2*(t S j*bit (t S j))+4*t S j + 4*mark T j ≤ 5*bit (t S j)+t S j*t S j+4 ∧
        3*bit (t S j)+5*t S j + 6*mark T j ≤ t S j*bit (t S j)+t S j*t S j+6 := by
      by_cases h : j ∈ T
      · simp [mark,h,zero j h,bit]
      · simpa [mark,h] using (pt _ (small j)).2
    have hh (i : P) : mark S i ≤ (if i ∈ S then u O i else 0) ∧
        2*u O i + 2*(if i ∈ S then u O i else 0) ≤ u O i * u O i + 3*mark S i := by
      have z := pp i
      have hu : u O i ≤ 6 := by
        unfold u
        rw [← rows i]
        exact sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      by_cases h : i ∈ S <;> simp [mark,h,he] at z ⊢ <;> interval_cases u O i <;> omega
    have x1 := sum_le_sum (s := univ) fun i _ => (hh i).1
    have x2 := sum_le_sum (s := univ) fun i _ => (hh i).2
    have y1 := sum_le_sum (s := univ) fun j _ => (hz j).1
    have y2 := sum_le_sum (s := univ) fun j _ => (hz j).2.1
    have y3 := sum_le_sum (s := univ) fun j _ => (hz j).2.2
    simp only [sum_add_distrib, ← mul_sum, total, u1, t1, t2, num, inc, sectionSum,
      sum_const, card_univ, Fintype.card_fin, smul_eq_mul, he] at x1 x2 y1 y2 y3
    have hu := u2 O
    by_contra! hc
    have ho : O.card ≤ 4 := by omega
    interval_cases O.card <;> omega

end GridBound

open GridBound in
theorem OG.S34c1362c2a42bf1313c8839cacd0088a :
    let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
    ∀ r : Finset (Fin 25) × Finset (Fin 30),
      (∀ i ∈ r.1, ∀ j ∈ r.2, (M.getD i.val 0).testBit j.val = false) →
      3*(r.1.card*r.2.card) + 13*r.1.card + 10*r.2.card ≤ 330 := by
  intro M r h
  apply GridBound.main
  intro i hi j hj
  have hz := h i hi j hj
  change (GridBound.M.getD i.val 0).testBit j.val = false at hz
  unfold GridBound.b
  rw [hz]
  rfl
