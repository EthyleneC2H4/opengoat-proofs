import Mathlib

-- Incidence and parity argument, formalized with Codex assistance.
set_option maxRecDepth 8192
set_option maxHeartbeats 820000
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
private def base : Finset P := {0,1,5,6,13,23}
private def C : Finset L := {2,4,7,8,12,19,23,24,28}
private def spec : Finset L := {1,9,11,13,18,22,27,29}
private def row (i : P) := M.getD i.val 0
private def rest (i : P) := if i ∈ base then 0 else row i
private def missed (m : ℕ) := C.filter fun j => m.testBit j.val = false
private def good (m e a : ℕ) : Bool :=
  (m == e) || (decide (1 ≤ a * (missed m).card) &&
    (decide (2 ≤ a * (missed m).card) || (m &&& 675555842 == e &&& 675555842)))
private def sweep : List P → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | _, 0, m, _, e, a => good m e a
  | [], _+1, _, _, _, _ => true
  | i::l, k+1, m, p, e, a =>
    sweep l (k+1) m p e a &&
      ((p &&& row i != 0) || sweep l k (m ||| row i) (p ||| (m &&& row i)) (e ||| rest i) (a + mark base i))
private def val (n : ℕ) (j : L) := if n.testBit j.val then 1 else 0
private theorem step (m p : ℕ) (i : P) (j : L)
    (cap : val m j + val p j + b i j ≤ 2)
    (ord : val p j ≤ val m j) :
    ((p &&& row i).testBit j.val = false) ∧
    val (m ||| row i) j + val (p ||| (m &&& row i)) j = val m j + val p j + b i j ∧
    val (p ||| (m &&& row i)) j ≤ val (m ||| row i) j := by
  change val m j + val p j + val (row i) j ≤ 2 at cap
  change _ ∧ _ = val m j + val p j + val (row i) j ∧ _
  simp only [val, Nat.testBit_or, Nat.testBit_and] at *
  cases hm : m.testBit j.val <;> cases hp : p.testBit j.val <;> cases hi : (row i).testBit j.val <;>
    simp [hm,hp,hi] at *
private theorem special : ∀ j : L, j ∈ spec → (675555842 : ℕ).testBit j.val = true := by decide +kernel
private theorem tiny : ∀ i : P, row i < 2^30 := by decide +kernel
private theorem sound (l : List P) (S : Finset P) (m p e a : ℕ) (T : Finset L) (j : L)
    (ok : sweep l S.card m p e a = true) (sub : ∀ i ∈ S, i ∈ l)
    (cap : ∀ r : L, val m r + val p r + t S r ≤ 2)
    (ord : ∀ r : L, val p r ≤ val m r)
    (ms : ∀ r : L, m.testBit r.val = false → (∀ i ∈ S, b i r = 0) → r ∈ T)
    (hit : m.testBit j.val = true ∨ ∃ i ∈ S, (row i).testBit j.val = true)
    (out : e.testBit j.val = false)
    (off : ∀ i ∈ S, (rest i).testBit j.val = false) :
    (if j ∈ spec then 2 else 1) ≤ (a + ∑ i ∈ S, mark base i) * (T ∩ C).card := by
  induction l generalizing S m p e a with
  | nil =>
    have hse : S = ∅ := eq_empty_iff_forall_notMem.mpr (fun i hi => List.not_mem_nil (sub i hi))
    subst S
    simp only [card_empty, sweep, good, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    have hm : m.testBit j.val = true := hit.resolve_right (by simp)
    have hsub : missed m ⊆ T ∩ C := by
      intro r hr
      obtain ⟨hr,hb⟩ := mem_filter.mp hr
      exact mem_inter.mpr ⟨ms r hb (by simp),hr⟩
    simp only [sum_empty,add_zero]
    apply le_trans _ (Nat.mul_le_mul_left a (card_le_card hsub))
    rcases ok with heq|⟨h1,h2⟩
    · rw [heq,out] at hm
      contradiction
    split
    · rename_i hj
      rcases h2 with h|h
      · exact h
      have hh := congrArg (fun x : ℕ => x.testBit j.val) h
      simp [Nat.testBit_and,hm,out,special j hj] at hh
    · exact h1
  | cons i l ih =>
    by_cases hi : i ∈ S
    · let R := S.erase i
      have eq : S.card = R.card+1 := (card_erase_add_one hi).symm
      have ht (r : L) : t R r + b i r = t S r := sum_erase_add _ (fun k => b k r) hi
      have hs (r : L) := step m p i r (by have := cap r; rw [← ht r] at this; omega) (ord r)
      have hn : p &&& row i = 0 := by
        apply Nat.eq_of_testBit_eq
        intro n
        by_cases h : n < 30
        · simpa using (hs ⟨n,h⟩).1
        · have hz := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (tiny i) (Nat.pow_le_pow_right (by decide) (by omega : 30 ≤ n)))
          simp [Nat.testBit_and,hz]
      rw [eq,sweep] at ok
      simp only [hn, bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at ok
      have sumid : a + ∑ k ∈ S, mark base k = (a+mark base i) + ∑ k ∈ R, mark base k := by
        have hx : (∑ k ∈ R, mark base k) + mark base i = _ := sum_erase_add _ (mark base) hi
        omega
      rw [sumid]
      apply ih R _ _ _ _ ok.2
      · intro k hk
        exact (List.mem_cons.mp (sub k (mem_erase.mp hk).2)).resolve_left (mem_erase.mp hk).1
      · intro r
        rw [(hs r).2.1]
        have := cap r
        rw [← ht r] at this
        omega
      · exact fun r => (hs r).2.2
      · intro r hr hr'
        simp only [Nat.testBit_or, Bool.or_eq_false_iff] at hr
        apply ms r hr.1
        intro k hk
        by_cases hki : k = i
        · subst k
          change val (row i) r = 0
          simp [val,hr.2]
        exact hr' k (mem_erase.mpr ⟨hki,hk⟩)
      · simp only [Nat.testBit_or,Bool.or_eq_true]
        rcases hit with h|⟨k,hk,h⟩
        · exact .inl (.inl h)
        by_cases hki : k = i
        · subst k
          exact .inl (.inr h)
        exact .inr ⟨k,mem_erase.mpr ⟨hki,hk⟩,h⟩
      · simp [Nat.testBit_or,out,off i hi]
      · exact fun k hk => off k (mem_erase.mp hk).2
    · have hOk : sweep l S.card m p e a = true := by
        cases h : S.card with
        | zero => rw [h,sweep] at ok; rw [sweep]; exact ok
        | succ n => rw [h,sweep,Bool.and_eq_true] at ok; exact ok.1
      apply ih S m p e a hOk _ cap ord ms hit out off
      intro k hk
      exact (List.mem_cons.mp (sub k hk)).resolve_left (fun h => hi (h ▸ hk))
private def common (S : Finset P) := univ.filter fun j : L => ∀ i ∈ S, (row i).testBit j.val = false
private theorem missing (S : Finset P) (i : P) (hi : i ∈ S) (j : L) (hj : j ∈ common S) : b i j = 0 := by
  have hx := (mem_filter.mp hj).2 i hi
  change val (row i) j = 0
  simp [val,hx]
private theorem shapeAux (S : Finset P) (T : Finset L) (ms : ∀ i ∈ S, ∀ j ∈ T, b i j = 0) (h : 52 < S.card*T.card) :
    S.card = 6 ∧ T.card = 9 ∧ ∀ r, t S r ≤ 2 := by
  have hi : 3*(S.card*T.card)+13*S.card+10*T.card ≤ 330 := main S T ms
  have limits : ∀ a : Fin 26, ∀ b : Fin 31, 52 < a.val*b.val →
      3*(a.val*b.val)+13*a.val+10*b.val ≤ 330 → a.val = 6 ∧ b.val = 9 := by decide +kernel
  have hs : S.card ≤ 25 := by simpa [P] using card_le_univ S
  have ht : T.card ≤ 30 := by simpa [L] using card_le_univ T
  obtain ⟨h6,h9⟩ : S.card = 6 ∧ T.card = 9 :=
    limits ⟨S.card,by omega⟩ ⟨T.card,by omega⟩ h hi
  have hh (j : L) : 3*t S j + 2*mark T j ≤ t S j*t S j + 2 := by
    by_cases hj : j ∈ T
    · have h0 : t S j = 0 := sum_eq_zero fun i hi => ms i hi j hj
      simp [mark, hj,h0]
    · simpa [mark,hj] using multi (t S j) 1
  refine ⟨h6,h9,?_⟩
  intro j
  by_contra! hn
  have hm : j ∉ T := by
    intro hj
    have h0 : t S j = 0 := sum_eq_zero fun i hi => ms i hi j hj
    omega
  have hhj : 3*t S j + 2*mark T j < t S j*t S j + 2 := by
    simp only [mark, ite_eq_right hm]
    have aux : ∀ n : ℕ, 2 < n → 3*n+2*0 < n*n+2 := by intro n h; nlinarith
    exact aux _ hn
  have bad := sum_lt_sum (s := univ) (fun r _ => hh r) ⟨j,mem_univ _,hhj⟩
  simp only [sum_add_distrib, ← mul_sum, total, t1,t2, sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,h6,h9] at bad
  omega
private theorem shape (S : Finset P) (h : 52 < S.card*(common S).card) :
    S.card = 6 ∧ (common S).card = 9 ∧ ∀ r, t S r ≤ 2 := shapeAux S (common S) (missing S) h
private theorem loss (S : Finset P) (j : L) (h : 52 < S.card*(common S).card)
    (hj : j ∉ common S)
    (off : ∀ i ∈ S, (rest i).testBit j.val = false)
    (checked : sweep (List.finRange 25) 6 0 0 0 0 = true) :
    (if j ∈ spec then 2 else 1) ≤ (S ∩ base).card * (common S ∩ C).card := by
  obtain ⟨h6, _, ht⟩ := shape S h
  have hh : ∃ i ∈ S, (row i).testBit j.val = true := by
    by_contra! hn
    exact hj (mem_filter.mpr ⟨mem_univ _,fun i hi => by simpa using hn i hi⟩)
  have hs : (∑ i ∈ S, mark base i) = (S ∩ base).card := by
    simp [mark]
  rw [← hs, ← Nat.zero_add (∑ i ∈ S, mark base i)]
  apply sound (List.finRange 25) S 0 0 0 0 (common S) j (by rw [h6]; exact checked)
    (fun i _ => List.mem_finRange i) (by simpa [val] using ht) (by simp [val]) _
    (.inr hh) (by simp) off
  intro r _ hr
  refine mem_filter.mpr ⟨mem_univ _,fun i hi => ?_⟩
  have hz : val (row i) r = 0 := hr i hi
  simpa [val] using hz
private theorem lifted (S B : Finset P) (j : L) (hj : j ∉ common S)
    (off : ∀ i ∈ S, (rest i).testBit j.val = false)
    (checked : sweep (List.finRange 25) 6 0 0 0 0 = true) :
    ((S ×ˢ common S) \ ((base ×ˢ C) ∪ (B ×ˢ common B))).card ≤ if j ∈ spec then 52 else 53 := by
  let D := S ×ˢ common S
  let H := (base ×ˢ C) ∪ (B ×ˢ common B)
  have h1 : ((S ∩ base) ×ˢ (common S ∩ C)) ⊆ D ∩ H := by
    intro e he
    obtain ⟨x,y⟩ := mem_product.mp he
    obtain ⟨xr,xa⟩ := mem_inter.mp x
    obtain ⟨yr,ya⟩ := mem_inter.mp y
    exact mem_inter.mpr ⟨mem_product.mpr ⟨xr,yr⟩,mem_union_left _ (mem_product.mpr ⟨xa,ya⟩)⟩
  have h2 := card_le_card h1
  rw [card_product] at h2
  have h3 := card_sdiff_add_card_inter D H
  have hd : D.card = S.card*(common S).card := card_product _ _
  change (D \ H).card ≤ _
  by_cases h : 52 < S.card*(common S).card
  · have hl := loss S j h hj off checked
    obtain ⟨a,b,_⟩ := shape S h
    rw [a,b] at hd
    by_cases hz : j ∈ spec <;> simp only [hz, ↓reduceIte] at hl ⊢ <;> omega
  · split <;> omega
private theorem checked : sweep (List.finRange 25) 6 0 0 0 0 = true := by decide +kernel
end GridBound

theorem OG.S43cb0a68d6a2f3f3c9fd49657d242ddf :
    let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
    let P := Fin 25
    let J := Fin 30
    let c := fun s : Finset P => Finset.univ.filter fun j : J => ∀ i ∈ s, (M.getD i.val 0).testBit j.val = false
    let A : Finset (P × J) := ({0,1,5,6,13,23} : Finset P) ×ˢ ({2,4,7,8,12,19,23,24,28} : Finset J)
    ∀ B : Finset P, (B = {2,7} ∨ B = {2,8} ∨ B = {2,9} ∨ B = {2,11} ∨ B = {2,14} ∨ B = {2,18}) →
      ∀ s : Finset P, ¬(10 ∈ s ∨ 19 ∈ s ∨ 22 ∈ c s) → ((s ×ˢ c s) \ (A ∪ (B ×ˢ c B))).card ≤ 52 := by
  intro M P J c A B hB S h
  have h2 : (2 : Fin 25) ∈ B := by
    rcases hB with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have h22 : (22 : Fin 30) ∉ GridBound.common S := fun hh => h (.inr (.inr hh))
  by_cases h2s : (2 : Fin 25) ∈ S
  · have hu : ∃ u : Fin 25, B = {2,u} := by
      rcases hB with rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨7,rfl⟩
      · exact ⟨8,rfl⟩
      · exact ⟨9,rfl⟩
      · exact ⟨11,rfl⟩
      · exact ⟨14,rfl⟩
      · exact ⟨18,rfl⟩
    obtain ⟨u,hu⟩ := hu
    let D := S ×ˢ c S
    let H := A ∪ (B ×ˢ c B)
    have card := Finset.card_sdiff_add_card_inter D H
    have hd : D.card = S.card * (c S).card := Finset.card_product _ _
    change (D \ H).card ≤ 52
    by_cases hl : 52 < S.card * (c S).card
    · have hs : S.card = 6 ∧ (c S).card = 9 := (GridBound.shape S hl).imp_right And.left
      let W := c ({u} : Finset P)
      have hw : W.card = 24 := (by decide +kernel : ∀ i : Fin 25, (GridBound.common {i}).card = 24) u
      have hsub : ({2} : Finset P) ×ˢ (c S ∩ W) ⊆ D ∩ H := by
        intro e he
        obtain ⟨he1,he2⟩ := Finset.mem_product.mp he
        have h0 := Finset.mem_singleton.mp he1
        obtain ⟨ha,hb⟩ := Finset.mem_inter.mp he2
        refine Finset.mem_inter.mpr ⟨Finset.mem_product.mpr ⟨h0.symm ▸ h2s,ha⟩,
          Finset.mem_union_right _ (Finset.mem_product.mpr ⟨h0.symm ▸ h2,?_⟩)⟩
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,fun i hi => ?_⟩
        rw [hu] at hi
        rcases Finset.mem_insert.mp hi with rfl|hi
        · exact (Finset.mem_filter.mp ha).2 _ h2s
        · exact (Finset.mem_filter.mp hb).2 i hi
      have hc := Finset.card_le_card hsub
      rw [Finset.card_product,Finset.card_singleton,one_mul] at hc
      have hcounts := Finset.card_union_add_card_inter (c S) W
      have hbound : (c S ∪ W).card ≤ 30 := by simpa [J] using Finset.card_le_univ (c S ∪ W)
      rw [hs.1,hs.2] at hd
      omega
    · omega
  · have off (i : Fin 25) (hi : i ∈ S) : (GridBound.rest i).testBit 22 = false := by
      have ha : ∀ r : Fin 25, (GridBound.rest r).testBit 22 = true → r = 2 ∨ r = 10 ∨ r = 19 := by decide +kernel
      apply Bool.eq_false_iff.mpr
      intro hv
      rcases ha i hv with rfl|rfl|rfl
      · exact h2s hi
      · exact h (.inl hi)
      · exact h (.inr (.inl hi))
    have hsp : (22 : Fin 30) ∈ GridBound.spec := by decide
    have hz := GridBound.lifted S B 22 h22 off GridBound.checked
    rw [ite_eq_left hsp] at hz
    exact hz
