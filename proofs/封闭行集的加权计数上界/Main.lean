import Mathlib

-- Incidence and parity argument, formalized with Codex assistance.
set_option maxRecDepth 8192
set_option maxHeartbeats 950000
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
private def line (k : L) := univ.filter fun i : P => b i k = 1
private def parallels (k : L) := univ.filter fun j : L => j ≠ k ∧ j.val/5 = k.val/5
private def rays (k : L) (p : P) := univ.filter fun j : L => j ≠ k ∧ b p j = 1
private theorem parallelFacts : ∀ k : L, (parallels k).card = 4 ∧ ∀ i : P, b i k + u (parallels k) i = 1 := by
  decide +kernel
private theorem pairFacts : ∀ k j : L, j ≠ k →
    (∑ i, b i k * b i j) = if j.val/5 = k.val/5 then 0 else 1 := by decide +kernel
private theorem rayFacts : ∀ k : L, ∀ p : P, b p k = 1 →
    (rays k p).card = 5 ∧ ∀ j ∈ parallels k, ∀ l ∈ rays k p,
    (∑ i, b i j * b i l) = 1 := by decide +kernel
private def col (S : Finset P) := univ.filter fun j : L => ∀ i ∈ S, (M.getD i.val 0).testBit j.val = false
private def charges (S : Finset P) (j : L) := univ.filter fun k : L => k ≠ j ∧
    ∀ i : P, (M.getD i.val 0).testBit j.val = false → ¬ (M.getD i.val 0).testBit k.val = false → i ∈ S
private theorem bzero (i : P) (j : L) : b i j = 0 ↔ (M.getD i.val 0).testBit j.val = false := by
  simp [b]
private theorem b01 (i : P) (j : L) : b i j = 0 ∨ b i j = 1 := by unfold b;split <;> simp
private theorem miss (S : Finset P) (i : P) (hi : i ∈ S) (j : L) (hj : j ∈ col S) : b i j = 0 :=
  (bzero i j).mpr ((mem_filter.mp hj).2 i hi)
private theorem rich (S : Finset P) (j k : L) (hk : k ∈ charges S j) : 4 ≤ t S k := by
  obtain ⟨hne,h⟩ := (mem_filter.mp hk).2
  have pt (i : P) : b i k ≤ (if i ∈ S then b i k else 0) + b i k*b i j := by
    rcases b01 i k with h0|h1
    · simp [h0]
    rcases b01 i j with h2|h2
    · have hs := h i ((bzero i j).mp h2) (fun z => by have := (bzero i k).mpr z;omega)
      simp [hs]
    · simp [h2]
  have hsum := sum_le_sum (s := univ) (fun i _ => pt i)
  rw [sum_add_distrib, sectionSum, cols, pairFacts k j (Ne.symm hne)] at hsum
  change 5 ≤ t S k + _ at hsum
  split at hsum <;> omega
private theorem project (S : Finset P) (k : L) (hk : 4 ≤ t S k)
    (closed : ∀ i, (∀ j ∈ col S, b i j = 0) → i ∈ S) :
    (S.card + 5*(col S).card ≤ 25 ∧ (col S).card ≤ 4) ∨
    (∃ m n : ℕ, m ≤ 4 ∧ n ≤ 4 ∧ S.card = 4 + m*n ∧ (col S).card + m + n = 9 ∧
      (m < 4 → ∃ j ∈ col S, k ∉ charges S j)) := by
  let T := col S
  let A := parallels k
  have ha : A.card = 4 := (parallelFacts k).1
  have linecount : ∑ i, b i k = 5 := cols k
  have outside (j : L) (hj : j ∈ T) (hn : j ∉ A) :
      ∃ i : P, b i k = 1 ∧ b i j = 1 ∧ i ∉ S := by
    have hjk : j ≠ k := by
      rintro rfl
      have hz : t S j = 0 := sum_eq_zero fun i hi => miss S i hi j hj
      omega
    have hdir : j.val/5 ≠ k.val/5 := fun h => hn (mem_filter.mpr ⟨mem_univ _,hjk,h⟩)
    have hz := pairFacts k j hjk
    rw [ite_eq_right hdir] at hz
    by_contra! bad
    have hh : ∑ i, b i k*b i j = 0 := by
      apply sum_eq_zero
      intro i _
      rcases b01 i k with hi|hi <;> rcases b01 i j with hi'|hi' <;> try simp [hi,hi']
      exact absurd (miss S i (bad i hi hi') j hj) (by omega)
    omega
  by_cases hs : T ⊆ A
  · left
    refine ⟨?_, (card_le_card hs).trans_eq ha⟩
    have ht (i : P) : mark S i + u T i ≤ 1 := by
      by_cases hi : i ∈ S
      · have hz : u T i = 0 := sum_eq_zero fun j hj => miss S i hi j hj
        simp [hz,mark,hi]
      · have hu : u T i ≤ u A i := sum_le_sum_of_subset_of_nonneg hs (by intros;omega)
        have hz : b i k + u A i = 1 := (parallelFacts k).2 i
        simp only [mark,ite_eq_right hi]
        omega
    have zz := sum_le_sum (s := univ) fun i _ => ht i
    simpa only [sum_add_distrib,total,u1,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
      Nat.mul_one] using zz
  right
  obtain ⟨j,hj,hn⟩ := not_subset.mp hs
  obtain ⟨p,hp,hpj,hps⟩ := outside j hj hn
  let B := rays k p
  have hb : B.card = 5 := (rayFacts k p hp).1
  have subp : insert p S ⊆ univ := subset_univ _
  have h5 : t (insert p S) k = 5 := by
    have le : t (insert p S) k ≤ 5 := le_trans (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _) (cols k).le
    have eq : t (insert p S) k = b p k + t S k := sum_insert hps
    omega
  have h4 : t S k = 4 := by
    have eq : t (insert p S) k = b p k + t S k := sum_insert hps
    omega
  have all_in (x : P) (hx : b x k = 1) : x = p ∨ x ∈ S := by
    by_contra! h
    have gg : t (insert x (insert p S)) k ≤ 5 :=
      le_trans (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _) (cols k).le
    have eq : t (insert x (insert p S)) k = b x k + t (insert p S) k :=
      sum_insert (by simpa using h)
    omega
  have sub : T ⊆ A ∪ B := by
    intro l hl
    by_cases h : l ∈ A
    · exact mem_union_left _ h
    obtain ⟨x,hx,hxl,hxs⟩ := outside l hl h
    have he := (all_in x hx).resolve_right hxs
    subst x
    have hne : l ≠ k := by
      intro h
      subst l
      have hz : t S k = 0 := sum_eq_zero fun i hi => miss S i hi k hl
      omega
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hne,hxl⟩)
  have hA (i : P) : b i k + u A i = 1 := (parallelFacts k).2 i
  have hB (i : P) (hi : b i k = 0) : u B i = 1 := by
    have hne : i ≠ p := fun h => by subst i;omega
    have pair := pairs i p
    rw [ite_eq_right hne,add_zero] at pair
    rw [← pair]
    unfold u B rays
    rw [sum_filter]
    apply sum_congr rfl
    intro l _
    by_cases hl : l = k
    · subst l; simp [hi]
    rcases b01 p l with h|h <;> simp [hl,h]
  have sep : ∀ a ∈ A, a ∉ B := by
    intro a h1 h2
    have ht := hA p
    have hpa : b p a = 1 := (mem_filter.mp h2).2.2
    have he : b p a ≤ u A p := single_le_sum (f := b p) (by intros;omega) h1
    omega
  have comb (U : Finset L) (i : P) :
      u (U \ T) i + u (U ∩ T) i = u U i := by
    unfold u
    have dis : Disjoint (U \ T) (U ∩ T) := disjoint_left.mpr (fun _ x y => (mem_sdiff.mp x).2 (mem_inter.mp y).2)
    have full : (U \ T) ∪ (U ∩ T) = U := by
      ext l
      simp only [mem_union,mem_sdiff,mem_inter]
      by_cases h : l ∈ T <;> simp [h]
    rw [← sum_union dis,full]
  have turn (U : Finset L) (i : P) (hi : i ∈ S) : u (U \ T) i = u U i := by
    have hz : u (U ∩ T) i = 0 := sum_eq_zero fun l hl => miss S i hi l (mem_inter.mp hl).2
    have := comb U i
    omega
  have tall (i : P) : u (A \ T) i * u (B \ T) i + mark S i * b i k = mark S i := by
    have ht := hA i
    by_cases hi : i ∈ S
    · rw [turn A i hi,turn B i hi]
      rcases b01 i k with hv|hv
      · have : u A i = 1 := by omega
        simp [this, hB i hv, mark,hi,hv]
      · have : u A i = 0 := by omega
        simp [this,hv]
    · simp only [mark,ite_eq_right hi,zero_mul,add_zero]
      by_cases h : b i k = 0
      · have hz : ¬ (∀ l ∈ T, b i l = 0) := fun z => hi (closed i z)
        push Not at hz
        obtain ⟨l,hl,hne⟩ := hz
        rcases mem_union.mp (sub hl) with ha'|hb'
        · have hh : b i l ≤ u (A ∩ T) i := single_le_sum (f := b i) (by intros;omega) (mem_inter.mpr ⟨ha',hl⟩)
          have := comb A i
          rw [show u (A \ T) i = 0 by omega,zero_mul]
        · have hh : b i l ≤ u (B ∩ T) i := single_le_sum (f := b i) (by intros;omega) (mem_inter.mpr ⟨hb',hl⟩)
          have := comb B i
          have := hB i h
          rw [show u (B \ T) i = 0 by omega,mul_zero]
      · have := comb A i
        rw [show u (A \ T) i = 0 by omega,zero_mul]
  have count : (∑ i, u (A \ T) i * u (B \ T) i) = (A \ T).card * (B \ T).card := by
    unfold u
    simp only [sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ _j ∈ A \ T, ∑ _l ∈ B \ T, 1 := by
        apply sum_congr rfl
        intro j hj
        rw [sum_comm]
        exact sum_congr rfl fun l hl => (rayFacts k p hp).2 j (mem_sdiff.mp hj).1 l (mem_sdiff.mp hl).1
      _ = _ := by simp
  have endsum : (∑ i, mark S i * b i k) = 4 := by
    rw [← h4]
    simp only [mark,ite_mul,one_mul,zero_mul,sectionSum,t]
  have val := sum_congr (show (univ : Finset P) = univ from rfl) (fun i _ => tall i)
  rw [sum_add_distrib, count, endsum, total] at val
  have hdis : Disjoint (A ∩ T) (B ∩ T) := disjoint_left.mpr fun _ ha' hb' =>
    sep _ (mem_inter.mp ha').1 (mem_inter.mp hb').1
  have het : (A ∩ T) ∪ (B ∩ T) = T := by
    ext a
    simp only [mem_union,mem_inter]
    constructor
    · exact fun h => h.elim And.right And.right
    · intro h
      exact (mem_union.mp (sub h)).imp (fun hx => ⟨hx,h⟩) (fun hx => ⟨hx,h⟩)
  have tot := card_union_of_disjoint hdis
  rw [het] at tot
  have hc1 := card_sdiff_add_card_inter A T
  have hc2 := card_sdiff_add_card_inter B T
  have jne : j ≠ k := by
    intro hx
    subst j
    have hz : t S k = 0 := sum_eq_zero fun i hi => miss S i hi k hj
    omega
  have pos : 0 < (B ∩ T).card := card_pos.mpr ⟨j,mem_inter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,jne,hpj⟩,hj⟩⟩
  refine ⟨(A \ T).card,(B \ T).card,by omega,by omega,by omega,?_,?_⟩
  · change T.card + (A \ T).card + (B \ T).card = 9
    omega
  intro hlt
  obtain ⟨l,hl⟩ := card_pos.mp (by omega : 0 < (A ∩ T).card)
  obtain ⟨la,lt⟩ := mem_inter.mp hl
  refine ⟨l,lt,fun h => hps ((mem_filter.mp h).2.2 p ?_ ?_)⟩
  · have hpa : b p l ≤ u A p := single_le_sum (f := b p) (by intros;omega) la
    have := hA p
    exact (bzero p l).mp (by omega)
  · exact fun h0 => by have := (bzero p k).mpr h0;omega
private def heavy (S : Finset P) := univ.filter fun j => 4 ≤ t S j
private def fee (S : Finset P) (j : L) := (charges S j).card + min (charges S j).card 1
private theorem incl (S : Finset P) (j : L) : charges S j ⊆ heavy S :=
  fun k hk => mem_filter.mpr ⟨mem_univ _,rich S j k hk⟩
private theorem moment (S : Finset P) :
    3 * (6*S.card) + 2*(col S).card + 6*(heavy S).card ≤ S.card*S.card + 5*S.card + 60 := by
  have hh (j : L) : 3*t S j + 2*mark (col S) j + 6*mark (heavy S) j ≤ t S j*t S j + 2 := by
    by_cases hj : j ∈ col S
    · have hz : t S j = 0 := sum_eq_zero fun i hi => miss S i hi j hj
      simp [hz,heavy,mark,hj]
    by_cases hb : j ∈ heavy S
    · have hz : 4 ≤ t S j := (mem_filter.mp hb).2
      simp only [mark,ite_eq_left hb,ite_eq_right hj]
      have aux : ∀ n : ℕ, 4 ≤ n → 3*n+2*0+6*1 ≤ n*n+2 := by intro n h;nlinarith
      exact aux _ hz
    · simpa [mark,hj,hb] using multi (t S j) 1
  have z := sum_le_sum (s := univ) fun j _ => hh j
  simp only [sum_add_distrib, ← mul_sum, total,t1,t2,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at z
  exact z
private theorem calcBound (r c h w : ℕ) (hr : 5 ≤ r) (hr' : r ≤ 9)
    (baseB : 3*(r*c)+13*r+10*c ≤ 330)
    (momentB : 3*(6*r)+2*c+6*h ≤ r*r+5*r+60)
    (z : h = 0 → w = 0)
    (upper : w ≤ c*(h+1))
    (geom : 0 < h → (r+5*c ≤ 25 ∧ c ≤ 4) ∨
      ∃ m n : ℕ, m ≤ 4 ∧ n ≤ 4 ∧ r = 4 + m*n ∧ c+m+n = 9 ∧
        (m < 4 → h = 1 → w + 2 ≤ 2*c)) :
    8*r+6*c+w ≤ 102 := by
  have hc : c < 31 := by
    have := Nat.mul_le_mul_right c hr
    omega
  have hq : h < 5 := by
    interval_cases r <;> omega
  by_cases hn : h = 0
  · have := z hn
    interval_cases r <;> omega
  have restr : (7 ≤ r → c ≤ 5) ∧ (r = 9 → c ≤ 3) ∧ (r = 8 → c = 5 → h = 1 → w+2 ≤ 2*c) := by
    rcases geom (by omega) with ⟨hx,hy⟩|⟨m,n,hm,hn,eq,eq',hp⟩
    · omega
    have lemma1 : ∀ i j : Fin 5, (3 ≤ i.val*j.val → 4 ≤ i.val+j.val) ∧
        i.val*j.val ≠ 5 ∧ (i.val*j.val=4 → i.val+j.val=4 → i.val < 4) := by decide +kernel
    have h1 : (3 ≤ m*n → 4 ≤ m+n) ∧ m*n ≠ 5 ∧ (m*n=4 → m+n=4 → m<4) :=
      lemma1 ⟨m,by omega⟩ ⟨n,by omega⟩
    omega
  have chk : ∀ i : Fin 10, ∀ j : Fin 31, ∀ k : Fin 5,
      5 ≤ i.val → 0 < k.val → 3*(6*i.val)+2*j.val+6*k.val ≤ i.val*i.val+5*i.val+60 →
      (7 ≤ i.val → j.val ≤ 5) → (i.val = 9 → j.val ≤ 3) →
      (i.val = 8 ∧ j.val = 5 ∧ k.val = 1) ∨
      8*i.val+6*j.val+j.val*(k.val+1) ≤ 102 := by decide +kernel
  have h' : (r=8 ∧ c=5 ∧ h=1) ∨ 8*r+6*c+c*(h+1) ≤ 102 :=
    chk ⟨r,by omega⟩ ⟨c,hc⟩ ⟨h,hq⟩ hr (Nat.pos_of_ne_zero hn) momentB restr.1 restr.2.1
  omega
private theorem budget (S : Finset P) (hs : 5 ≤ S.card) (hs' : S.card ≤ 9)
  (hc : ∀ i, (∀ j ∈ col S, b i j = 0) → i ∈ S) :
  8*S.card + 6*(col S).card + ∑ j ∈ col S, fee S j ≤ 102 := by
  have charge (j : L) : fee S j ≤ (heavy S).card+1 :=
    Nat.add_le_add (card_le_card (incl S j)) (min_le_right _ _)
  refine calcBound S.card (col S).card (heavy S).card _ hs hs' (main S (col S) (miss S)) (moment S) ?_ ?_ ?_
  · intro he
    apply sum_eq_zero
    intro j _
    unfold fee
    have := card_le_card (incl S j)
    omega
  · simpa only [sum_const,smul_eq_mul] using sum_le_sum (s := col S) (fun j _ => charge j)
  · intro hp
    obtain ⟨k,hk⟩ := card_pos.mp hp
    rcases project S k (mem_filter.mp hk).2 hc with h|⟨m,n,hm,hn,he,hc',hpar⟩
    · exact Or.inl h
    refine Or.inr ⟨m,n,hm,hn,he,hc',?_⟩
    intro hm' h1
    obtain ⟨j,hj,hjk⟩ := hpar hm'
    have hj0 : (charges S j).card = 0 := by
      have hsub : charges S j ⊆ (heavy S).erase k := by
        intro l hl
        exact mem_erase.mpr ⟨fun h => hjk (h ▸ hl),incl S j hl⟩
      have hle := card_le_card hsub
      rw [card_erase_of_mem hk,h1] at hle
      omega
    have hf : fee S j = 0 := by simp [fee,hj0]
    have upper := sum_le_sum (s := (col S).erase j) fun l _ => charge l
    rw [sum_const,smul_eq_mul,card_erase_of_mem hj,h1] at upper
    have hy := sum_erase_add (col S) (fee S) hj
    have hz := card_pos.mpr (show (col S).Nonempty from ⟨j,hj⟩)
    omega
end GridBound
theorem OG.S5c0b2ad18b0eb193ecdfb14b9a38de22 :
    let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]; let z : Fin 25 → Fin 30 → Prop := fun i j => (M.getD i.val 0).testBit j.val = false; let P:=Fin 25; let J:=Fin 30; let B:=Finset P; let H:=Finset B; let col:=fun S:B => Finset.univ.filter (fun j:J => ∀ i∈S,z i j); let ok:=fun S:B => 5≤S.card ∧ S.card≤9 ∧ ∀ i,(∀ j∈col S,z i j) → i∈S; let cost:=fun S:B => 8*S.card+6*(col S).card+∑ j∈col S, let n:=(Finset.univ.filter (fun k:J => k≠j ∧ ∀ i:P,z i j → ¬ z i k → i∈S)).card; n+min n 1; ∀ S,ok S → cost S≤102 := by
  intro M z P J B H col ok cost S h
  obtain ⟨lo,hi,hc⟩ := h
  exact GridBound.budget S lo hi (fun i hh => hc i (fun j hj => (GridBound.bzero _ _).mp (hh j hj)))
