import Mathlib

-- Affine symmetry reduction and finite line search, formalized with Codex assistance.
set_option maxRecDepth 12000
set_option maxHeartbeats 640000
open Finset
namespace GridBound
abbrev P := Fin 25
abbrev L := Fin 30
private def M : List ℕ := [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
private def b (i : P) (j : L) : ℕ := if (M.getD i.val 0).testBit j.val then 1 else 0

private def A : Finset P := {0,1,5,6,13,23}
private def C : Finset L := {2,4,7,8,12,19,23,24,28}
private def z (i : P) (j : L) := (M.getD i.val 0).testBit j.val = false
private def mask (j : L) : ℕ := ([1082401, 2164802, 4329604, 8659208, 17318416, 17043521, 1581186, 2146564, 4261384, 8521776, 8470657, 16909570, 1313284, 2625576, 4235344, 4720897, 8425986, 16850980, 1196104, 2360464, 2236929, 4472866, 8913988, 16812168, 1118480, 31, 992, 31744, 1015808, 32505856] : List ℕ).getD j.val 0
private def motions : List (List ℕ × List ℕ) := [
  ([23,0,7,14,16,6,13,15,22,4,19,21,3,5,12,2,9,11,18,20,10,17,24,1,8],[22,20,23,21,24,3,0,2,4,1,16,15,19,18,17,29,25,26,27,28,9,5,6,7,8,10,14,13,12,11]),
  ([1,0,4,3,2,6,5,9,8,7,11,10,14,13,12,16,15,19,18,17,21,20,24,23,22],[1,0,4,3,2,21,20,24,23,22,16,15,19,18,17,11,10,14,13,12,6,5,9,8,7,25,26,27,28,29]),
  ([6,5,9,8,7,1,0,4,3,2,21,20,24,23,22,16,15,19,18,17,11,10,14,13,12],[1,0,4,3,2,5,9,8,7,6,14,13,12,11,10,18,17,16,15,19,22,21,20,24,23,26,25,29,28,27]),
  ([6,13,15,22,4,23,0,7,14,16,10,17,24,1,8,2,9,11,18,20,19,21,3,5,12],[22,20,23,21,24,5,6,7,8,9,26,27,28,29,25,18,17,16,15,19,1,3,0,2,4,14,10,11,12,13]),
  ([13,5,2,24,16,1,23,15,12,9,19,11,8,0,22,7,4,21,18,10,20,17,14,6,3],[6,9,7,5,8,3,0,2,4,1,14,13,12,11,10,27,26,25,29,28,20,21,22,23,24,17,16,15,19,18]),
  ([0,23,16,14,7,13,6,4,22,15,21,19,12,5,3,9,2,20,18,11,17,10,8,1,24],[20,22,24,21,23,5,9,8,7,6,25,29,28,27,26,15,16,17,18,19,0,3,1,4,2,10,14,13,12,11]),
  ([5,6,7,8,9,0,1,2,3,4,20,21,22,23,24,15,16,17,18,19,10,11,12,13,14],[0,1,2,3,4,21,22,23,24,20,17,18,19,15,16,13,14,10,11,12,9,5,6,7,8,26,25,29,28,27])]
private def fp (g : List ℕ × List ℕ) (i : P) : P := ⟨g.1.getD i.val 0 % 25, Nat.mod_lt _ (by decide)⟩
private def fl (g : List ℕ × List ℕ) (j : L) : L := ⟨g.2.getD j.val 0 % 30, Nat.mod_lt _ (by decide)⟩
private def code (T : Finset L) := ∑ j ∈ T, (2:ℕ)^j.val
private def moved (g : List ℕ × List ℕ) (T : Finset L) := ∑ j ∈ T, (2:ℕ)^(fl g j).val
private def allowed (n : ℕ) : Prop :=
  n ∈ ([35692672, 134252612, 134750728, 1115268, 1314952, 1577473, 8520840, 33628304, 34079880] : List ℕ) ∨
  n ∈ ([1085508, 1097872, 1188100, 1574152, 1589284, 2134145, 33621252, 33820720, 34080804, 35131456] : List ℕ) ∨
  n ∈ ([8652930, 33589520, 8524033, 34083074] : List ℕ) ∨
  n ∈ ([2623620, 8422672, 8429700, 42469504, 134484228, 134746192, 151523456, 8917136] : List ℕ)
private instance (n : ℕ) : Decidable (allowed n) := by unfold allowed;infer_instance
private def uncovered (m : ℕ) := A.filter fun i => m.testBit i.val = false
private def ok (m : ℕ) (T : Finset L) :=
  decide ((uncovered m).card*(C ∩ T).card < 3) ||
  (motions.any fun g => decide (moved g T < code T)) || decide (allowed (code T))

-- m records points already hit, and p records points hit twice.
private def scan : List L → ℕ → ℕ → ℕ → ℕ → Finset L → Bool
  | _, 0, _, m, _, T => ok m T
  | [], _+1, _, _, _, _ => true
  | j::l, k+1, d, m, p, T =>
    scan l (k+1) d m p T &&
      (decide (j.val / 5 < d) || (p &&& mask j != 0) ||
        scan l k (j.val / 5 + 1) (m ||| mask j) (p ||| (m &&& mask j)) (insert j T))
private theorem valid : ∀ g ∈ motions,
    (∀ i k, fp g i = fp g k → i = k) ∧ (∀ j l, fl g j = fl g l → j = l) ∧
    (∀ i j, (M.getD (fp g i).val 0).testBit (fl g j).val = (M.getD i.val 0).testBit j.val) ∧
    A.image (fp g) = A ∧ C.image (fl g) = C := by decide +kernel
private theorem masks : ∀ i : P, ∀ j : L, (mask j).testBit i.val = (M.getD i.val 0).testBit j.val :=
  by decide +kernel
private theorem small : ∀ j, mask j < 2^25 := by decide +kernel
private theorem cols : ∀ j : L, ∑ i, b i j = 5 := by decide +kernel
private theorem dual : ∀ j l : L, (∑ i, b i j * b i l) ≤ 1 + if j = l then 4 else 0 := by decide +kernel
private def u (T : Finset L) (i : P) := ∑ j ∈ T, b i j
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
private theorem pairFacts : ∀ k j : L, j ≠ k →
    (∑ i, b i k * b i j) = if j.val/5 = k.val/5 then 0 else 1 := by decide +kernel
private def mark {α : Type} [DecidableEq α] (S : Finset α) (i : α) := if i ∈ S then 1 else 0
private theorem total {α : Type} [Fintype α] [DecidableEq α] (S : Finset α) :
    ∑ i, mark S i = S.card := by simp [mark]
private theorem rules (S : Finset P) (T : Finset L) (hs : S.card = 10) (ht : T.card = 5)
    (miss : ∀ i ∈ S, ∀ j ∈ T, z i j) :
    (∀ i, u T i ≤ 2) ∧ (∀ j ∈ T, ∀ l ∈ T, j ≠ l → j.val/5 ≠ l.val/5) := by
  have zz (i) (hi : i ∈ S) : u T i = 0 := by
    apply sum_eq_zero
    intro j hj
    have h : (M.getD i.val 0).testBit j.val = false := miss i hi j hj
    unfold b
    rw [h]
    rfl
  have point (i : P) : 3*u T i + 2*mark S i ≤ u T i*u T i + 2 := by
    by_cases h : i ∈ S
    · simp [mark,h,zz i h]
    simp only [mark,ite_eq_right h]
    exact (show ∀ n : ℕ, 3*n+2*0 ≤ n*n+2 by
      intro n
      rcases le_or_gt n 1 with hn|hn <;> nlinarith) (u T i)
  have upper := u2 T
  rw [ht] at upper
  have lower := sum_le_sum (s := univ) fun i _ => point i
  simp only [sum_add_distrib,← mul_sum,u1,total,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,hs,ht] at lower
  constructor
  · intro i
    by_contra! hi
    have hn : i ∉ S := fun h => by have := zz i h; omega
    have strict : 3*u T i + 2*mark S i < u T i*u T i + 2 := by
      simp only [mark,ite_eq_right hn]
      exact (show ∀ n : ℕ, 2 < n → 3*n+2*0 < n*n+2 by intro n h; nlinarith) _ hi
    have bad := sum_lt_sum (s := univ) (fun k _ => point k) ⟨i,mem_univ _,strict⟩
    simp only [sum_add_distrib,← mul_sum,u1,total,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,hs,ht] at bad
    omega
  · intro j hj l hl hne he
    have strict : (∑ i, b i j*b i l) < 1 + if j = l then 4 else 0 := by
      rw [pairFacts j l (Ne.symm hne),ite_eq_left he.symm,ite_eq_right hne]
      decide
    have bad : (∑ i, u T i*u T i) < T.card*T.card + 4*T.card := by
      unfold u
      simp only [sum_mul]
      simp only [mul_sum]
      rw [sum_comm]
      calc
        _ < ∑ j ∈ T, ∑ l ∈ T, (1 + if j = l then 4 else 0) := by
          apply sum_lt_sum
          · intro q _
            rw [sum_comm]
            exact sum_le_sum fun w _ => dual q w
          · refine ⟨j,hj,?_⟩
            rw [sum_comm]
            exact sum_lt_sum (fun w _ => dual j w) ⟨l,hl,strict⟩
        _ = _ := by simp [sum_add_distrib,Nat.mul_comm 4]
    rw [ht] at bad
    omega
private def hit (m : ℕ) (i : P) := if m.testBit i.val then 1 else 0
private theorem advance (m p : ℕ) (i : P) (j : L)
    (cap : hit m i + hit p i + b i j ≤ 2)
    (ord : hit p i ≤ hit m i) :
    ((p &&& mask j).testBit i.val = false) ∧
    hit (m ||| mask j) i + hit (p ||| (m &&& mask j)) i = hit m i + hit p i + b i j ∧
    hit (p ||| (m &&& mask j)) i ≤ hit (m ||| mask j) i := by
  simp only [hit,b,Nat.testBit_or,Nat.testBit_and,masks] at *
  cases hm : m.testBit i.val <;> cases hp : p.testBit i.val <;>
    cases hj : (M.getD i.val 0).testBit j.val <;> simp only [hm,hp,hj] at * <;> simp at *
private theorem finish (S : Finset P) (T : Finset L) (m : ℕ)
    (ok' : ok m T = true)
    (hide : ∀ i ∈ S, m.testBit i.val = false)
    (overlap : 3 ≤ (A ∩ S).card*(C ∩ T).card)
    (least : ∀ g ∈ motions, code T ≤ moved g T) : allowed (code T) := by
  have hs : A ∩ S ⊆ uncovered m := by
    intro i hi
    obtain ⟨ha,h⟩ := mem_inter.mp hi
    exact mem_filter.mpr ⟨ha,hide i h⟩
  have large := le_trans overlap (Nat.mul_le_mul_right _ (card_le_card hs))
  simp only [ok,Bool.or_eq_true, decide_eq_true_eq,List.any_eq_true] at ok'
  rcases ok' with (h|⟨g,hg,h⟩)|h
  · exact (not_lt_of_ge large h).elim
  · exact (not_lt_of_ge (least g hg) h).elim
  · exact h
-- R is the part yet to be chosen, T the part already chosen.
private theorem complete (S : Finset P) (Y : Finset L)
    (miss : ∀ i ∈ S, ∀ j ∈ Y, z i j)
    (apart : ∀ j ∈ Y, ∀ l ∈ Y, j ≠ l → j.val/5 ≠ l.val/5)
    (overlap : 3 ≤ (A ∩ S).card*(C ∩ Y).card)
    (least : ∀ g ∈ motions, code Y ≤ moved g Y)
    (l : List L) (R T : Finset L) (d m p : ℕ)
    (ok' : scan l R.card d m p T = true)
    (sorted : l.Pairwise (fun j k => j.val ≤ k.val))
    (sub : ∀ j ∈ R, j ∈ l)
    (eq : R ∪ T = Y)
    (lo : ∀ j ∈ R, d ≤ j.val/5)
    (cap : ∀ i : P, hit m i + hit p i + u R i ≤ 2)
    (ord : ∀ i : P, hit p i ≤ hit m i)
    (hide : ∀ i ∈ S, m.testBit i.val = false) : allowed (code Y) := by
  induction l generalizing R T d m p with
  | nil =>
    have empty : R = ∅ := eq_empty_iff_forall_notMem.mpr fun j hj => List.not_mem_nil (sub j hj)
    subst R
    rw [empty_union] at eq
    subst T
    rw [card_empty,scan] at ok'
    exact finish S Y m ok' hide overlap least
  | cons j l ih =>
    obtain ⟨hs,hl⟩ := List.pairwise_cons.mp sorted
    by_cases hj : j ∈ R
    · let R' := R.erase j
      have size : R.card = R'.card + 1 := (card_erase_add_one hj).symm
      have inc (q : L) (hq : q ∈ R) : q ∈ Y :=
        eq ▸ (mem_union_left T hq)
      have rest (k : L) (hk : k ∈ R') : k ∈ l :=
        (List.mem_cons.mp (sub k (mem_erase.mp hk).2)).resolve_left (mem_erase.mp hk).1
      have hu (i : P) : u R' i + b i j = u R i := sum_erase_add _ (b i) hj
      have step (i : P) := advance m p i j (by have := cap i; rw [← hu i] at this; omega) (ord i)
      have hn : p &&& mask j = 0 := by
        apply Nat.eq_of_testBit_eq
        intro n
        by_cases h : n < 25
        · simpa using (step ⟨n,h⟩).1
        · have hz := Nat.testBit_eq_false_of_lt
            (lt_of_lt_of_le (small j) (Nat.pow_le_pow_right (by decide) (by omega : 25 ≤ n)))
          simp [Nat.testBit_and,hz]
      rw [size,scan] at ok'
      have hdir := lo j hj
      simp only [hn, bne_self_eq_false, Bool.or_false, Bool.false_or, Bool.and_eq_true,
        decide_eq_false (not_lt_of_ge hdir)] at ok'
      apply ih R' (insert j T) _ _ _ ok'.2 hl rest
      · rw [← eq]
        ext k
        simp only [R', mem_union,mem_erase,mem_insert]
        by_cases hk : k = j
        · subst k; simp [hj]
        · simp [hk]
      · intro k hk
        have same := apart j (inc j hj) k (inc k (mem_erase.mp hk).2) (Ne.symm (mem_erase.mp hk).1)
        have hle := hs k (rest k hk)
        omega
      · intro i
        rw [(step i).2.1]
        have := cap i
        rw [← hu i] at this
        omega
      · exact fun i => (step i).2.2
      · intro i hi
        have z0 : (M.getD i.val 0).testBit j.val = false := miss i hi j (inc _ hj)
        rw [Nat.testBit_or, hide i hi, masks, z0];rfl
    · have o : scan l R.card d m p T = true := by
        cases h : R.card with
        | zero => rw [h,scan] at ok';rw [scan];exact ok'
        | succ n => rw [h,scan,Bool.and_eq_true] at ok';exact ok'.1
      apply ih R T d m p o hl _ eq lo cap ord hide
      intro k hk
      exact (List.mem_cons.mp (sub k hk)).resolve_left (fun h => hj (h ▸ hk))
private theorem checked : scan (List.finRange 30) 5 0 0 0 ∅ = true := by decide +kernel
end GridBound

open GridBound in
theorem OG.S41de9c669b496b6e9302c39a33877975 :
    ∀ B : (Finset (Fin 25) × Finset (Fin 30)), let A : Finset (Fin 25) × Finset (Fin 30) := ({0,1,5,6,13,23}, {2,4,7,8,12,19,23,24,28}); let M : List ℕ := [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688]; let z : Fin 25 → Fin 30 → Prop := fun i j => (M.getD i.val 0).testBit j.val = false; let least := fun D : Finset (Fin 25) × Finset (Fin 30) => ∀ (e : Equiv.Perm (Fin 25)) (f : Equiv.Perm (Fin 30)), (∀ i j, z (e i) (f j) ↔ z i j) → (A.1.map e.toEmbedding, A.2.map f.toEmbedding) = A → (∑ j ∈ D.2, 2^j.val : ℕ) ≤ ∑ j ∈ D.2.map f.toEmbedding, 2^j.val; least B → B.1.card = 10 → B.2.card = 5 → (∀ i ∈ B.1, ∀ j ∈ B.2, z i j) → 3 ≤ (A.1 ∩ B.1).card * (A.2 ∩ B.2).card → (∑ j ∈ B.2, 2^j.val : ℕ) ∈ ([35692672, 134252612, 134750728, 1115268, 1314952, 1577473, 8520840, 33628304, 34079880] : List ℕ) ∨ (∑ j ∈ B.2, 2^j.val : ℕ) ∈ ([1085508, 1097872, 1188100, 1574152, 1589284, 2134145, 33621252, 33820720, 34080804, 35131456] : List ℕ) ∨ (∑ j ∈ B.2, 2^j.val : ℕ) ∈ ([8652930, 33589520, 8524033, 34083074] : List ℕ) ∨ (∑ j ∈ B.2, 2^j.val : ℕ) ∈ ([2623620, 8422672, 8429700, 42469504, 134484228, 134746192, 151523456, 8917136] : List ℕ) := by
  intro B A M z least hleast hs ht hz hover
  have symm (g) (hg : g ∈ GridBound.motions) :
      GridBound.code B.2 ≤ GridBound.moved g B.2 := by
    obtain ⟨he,hf,hz',ha,hc⟩ := GridBound.valid g hg
    let e : Equiv.Perm (Fin 25) := Equiv.ofBijective (GridBound.fp g)
      (Finite.injective_iff_bijective.mp (fun {i j} h => he i j h))
    let f : Equiv.Perm (Fin 30) := Equiv.ofBijective (GridBound.fl g)
      (Finite.injective_iff_bijective.mp (fun {i j} h => hf i j h))
    have inc (i j) : z (e i) (f j) ↔ z i j := by
      exact iff_of_eq (congrArg (fun x : Bool => x = false) (hz' i j))
    have fix : (A.1.map e.toEmbedding,A.2.map f.toEmbedding) = A := by
      apply Prod.ext
      · change A.1.map e.toEmbedding = A.1
        rw [Finset.map_eq_image]
        exact ha
      · change A.2.map f.toEmbedding = A.2
        rw [Finset.map_eq_image]
        exact hc
    have eq := hleast e f inc fix
    rw [Finset.sum_map] at eq
    exact eq
  obtain ⟨bound,distinct⟩ := GridBound.rules B.1 B.2 hs ht hz
  apply GridBound.complete B.1 B.2 hz distinct hover symm (List.finRange 30) B.2 ∅ 0 0 0
  · rw [ht]; exact GridBound.checked
  · decide +kernel
  · exact fun j _ => List.mem_finRange j
  · exact Finset.union_empty _
  · exact fun _ _ => Nat.zero_le _
  · simpa [GridBound.hit] using bound
  · simp [GridBound.hit]
  · simp
