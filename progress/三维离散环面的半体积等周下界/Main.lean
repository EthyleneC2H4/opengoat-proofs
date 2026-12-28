import Mathlib

-- Formalized with Codex assistance.
namespace HalfTorus
open Finset
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

def disagree (S : Finset G) (x y : G) : ℕ :=
  if ¬ (x ∈ S ↔ y ∈ S) then 1 else 0

def D (S : Finset G) (t : G) := ∑ x, disagree S x (x+t)

lemma triangle (S : Finset G) (t u : G) : D S (t+u) ≤ D S t + D S u := by
  unfold D
  have h := Equiv.sum_comp (Equiv.addRight t) (fun x => disagree S x (x+u))
  rw [← h,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  change disagree S x (x+(t+u)) ≤ disagree S x (x+t) + disagree S (x+t) (x+t+u)
  rw [← add_assoc]
  by_cases a : x ∈ S <;> by_cases b : x+t ∈ S <;> by_cases c : x+t+u ∈ S <;>
    simp [disagree,a,b,c]

lemma rev (S : Finset G) (t : G) : D S (-t) = D S t := by
  unfold D
  rw [← Equiv.sum_comp (Equiv.addRight t) (fun x => disagree S x (x + -t))]
  apply sum_congr rfl
  intro x _
  change disagree S (x+t) (x+t + -t) = _
  rw [add_neg_cancel_right]
  simp only [disagree,iff_comm (a := x+t ∈ S)]

lemma telesc (S : Finset G) (v : G) (k : ℕ) : D S (k • v) ≤ k * D S v := by
  induction k with
  | zero => simp [D,disagree]
  | succ k ih =>
    rw [succ_nsmul,Nat.succ_mul]
    exact (triangle S _ _).trans (Nat.add_le_add_right ih _)

-- Pair a translation with the translation half a period away, using
-- opposite routes whose lengths add up to exactly half a period.
lemma opposite (S : Finset G) (v : G) (h r : ℕ) (hr : r < h+h)
    (period : (h+h) • v = 0) :
    D S (r • v) + D S (r • v + h • v) ≤ h * D S v := by
  by_cases e : r ≤ h
  · have eq : r • v + h • v = -((h-r) • v) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← add_smul,← add_smul,show r+h+(h-r)=h+h by omega,period]
    rw [eq,rev]
    exact (Nat.add_le_add (telesc S v r) (telesc S v (h-r))).trans
      (by rw [← Nat.add_mul,show r+(h-r)=h by omega])
  · have e1 : r • v = -((h+h-r) • v) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← add_smul,show r+(h+h-r)=h+h by omega,period]
    have e2 : r • v + h • v = (r-h) • v := by
      rw [← add_smul,show r+h = h+h+(r-h) by omega,add_smul,period,zero_add]
    conv_lhs => arg 1; rw [e1,rev]
    rw [e2]
    exact (Nat.add_le_add (telesc S v (h+h-r)) (telesc S v (r-h))).trans
      (by rw [← Nat.add_mul,show (h+h-r)+(r-h)=h by omega])

lemma average (S : Finset G) (hs : 2*S.card = Fintype.card G) :
    ∑ t, D S t = Fintype.card G * S.card := by
  have each (x : G) : ∑ t, disagree S x (x+t) = S.card := by
    change ∑ t, disagree S x (Equiv.addLeft x t) = S.card
    rw [Equiv.sum_comp (Equiv.addLeft x) (disagree S x)]
    unfold disagree
    rw [← Finset.card_filter]
    by_cases h : x ∈ S
    · have e : univ.filter (fun y => ¬ (x ∈ S ↔ y ∈ S)) = (Sᶜ : Finset G) := by
        ext y; simp [h]
      rw [e,card_compl]
      omega
    · have e : univ.filter (fun y => ¬ (x ∈ S ↔ y ∈ S)) = S := by ext y; simp [h]
      rw [e]
  unfold D
  rw [Finset.sum_comm]
  simp_rw [each]
  simp

abbrev Space (m : ℕ) := ZMod m × ZMod m × ZMod m

lemma averaged {m : ℕ} [NeZero m] (S : Finset (Space m))
    (hm : 2 ≤ m) (he : Even m) (hs : 2*S.card = m^3) :
    2*m^2 ≤ D S (1,0,0) + D S (0,1,0) + D S (0,0,1) := by
  obtain ⟨h,hhalf⟩ := he
  let u : Space m := (1,0,0)
  let v : Space m := (0,1,0)
  let w : Space m := (0,0,1)
  let z := h • u + h • v + h • w
  let E := D S u + D S v + D S w
  have abc (a b c : Space m) : D S (a+b+c) ≤ D S a + D S b + D S c :=
    (triangle S _ _).trans (Nat.add_le_add_right (triangle S _ _) _)
  have per (t : Space m) : (h+h) • t = 0 := by
    rw [← hhalf]
    ext <;> simp [nsmul_eq_mul]
  have both (t : Space m) : D S t + D S (t+z) ≤ h*E := by
    obtain ⟨a,b,c⟩ := t
    have showt : (a,b,c) = a.val • u + b.val • v + c.val • w := by
      ext <;> simp [u,v,w,nsmul_eq_mul]
    rw [showt,show a.val • u + b.val • v + c.val • w + z =
        a.val • u + h • u + (b.val • v + h • v) + (c.val • w + h • w) by unfold z; abel]
    apply (Nat.add_le_add (abc _ _ _) (abc _ _ _)).trans
    have hu := opposite S u h a.val (by rw [← hhalf]; exact ZMod.val_lt _) (per u)
    have hv := opposite S v h b.val (by rw [← hhalf]; exact ZMod.val_lt _) (per v)
    have hw := opposite S w h c.val (by rw [← hhalf]; exact ZMod.val_lt _) (per w)
    unfold E
    simp only [Nat.mul_add]
    omega
  have cardG : Fintype.card (Space m) = m^3 := by simp [Space,Fintype.card_prod,ZMod.card]; ring
  have eS := average S (hs.trans cardG.symm)
  have g := Finset.sum_le_sum (s := Finset.univ) (fun t _ => both t)
  have shift : ∑ t, D S (t+z) = ∑ t, D S t := Equiv.sum_comp (Equiv.addRight z) (D S)
  rw [Finset.sum_add_distrib,shift,eS,sum_const,card_univ,cardG,smul_eq_mul,← Nat.mul_add] at g
  have cor := Nat.le_of_mul_le_mul_left g (by positivity)
  change 2*m^2 ≤ E
  apply Nat.le_of_mul_le_mul_left (c := h)
  · calc
      _ = m^3 := by rw [hhalf]; ring
      _ = S.card + S.card := by omega
      _ ≤ _ := cor
  · omega

end HalfTorus

theorem OG.S49d704acc154eee6b8a625dca1c466f7 :
    ∀ (m : ℕ) [NeZero m], 2 ≤ m → Even m → ∀ S : Finset (ZMod m × ZMod m × ZMod m), 2 * S.card = m ^ 3 →
      let e : Fin 3 → ZMod m × ZMod m × ZMod m := ![(1, 0, 0), (0, 1, 0), (0, 0, 1)]
      2 * m ^ 2 ≤ ((Finset.univ : Finset ((ZMod m × ZMod m × ZMod m) × Fin 3)).filter
          (fun q => ¬ ((q.1 ∈ S) ↔ (q.1 + e q.2 ∈ S)))).card
     := by
  intro m inst hm he S hs
  dsimp only
  rw [Finset.card_filter,Fintype.sum_prod_type,Finset.sum_comm,Fin.sum_univ_three]
  exact HalfTorus.averaged S hm he hs
