import Mathlib
import PEqualNP.Defs.CircuitLowerBounds

-- Formalized with Codex assistance.
-- Extend a transducer on triangular adjacency strings to all encoded pairs.
namespace TriangleLift
open Turing
set_option backward.isDefEq.respectTransparency false

inductive Tape | io | tmp | saved | count deriving DecidableEq, Fintype
inductive Phase | header | start | fill | reset | clear | send | dropTmp | dropSaved | dropCount
  deriving DecidableEq, Fintype

abbrev Aux := TM2ComputableAux Bool Bool
variable (u : Aux)
abbrev I := u.tm.K ⊕ Tape
abbrev Sym : I u → Type
  | .inl k => u.tm.Γ k
  | .inr _ => Bool
abbrev Lab := u.tm.Λ ⊕ Phase
abbrev Var := u.tm.σ × Option Bool
abbrev Code := TM2.Stmt (Sym u) (Lab u) (Var u)
abbrev Conf := TM2.Cfg (Sym u) (Lab u) (Var u)
abbrev Store := (k : u.tm.K) → List (u.tm.Γ k)

def tapes (s : Store u) (x y z w : List Bool) : (k : I u) → List (Sym u k)
  | .inl k => s k
  | .inr .io => x
  | .inr .tmp => y
  | .inr .saved => z
  | .inr .count => w

theorem updMain (s : Store u) (x y z w : List Bool) (k : u.tm.K) (v : List (u.tm.Γ k)) :
    Function.update (tapes u s x y z w) (.inl k) v =
    tapes u (Function.update s k v) x y z w := by
  funext j
  cases j with
  | inl a =>
    by_cases h : a = k
    · subst a; rw [Function.update_self]; change v = Function.update s k v k; simp
    · rw [Function.update_of_ne (show (Sum.inl a : I u) ≠ .inl k by simp [h])]
      change s a = Function.update s k v a
      rw [Function.update_of_ne h]
  | inr a =>
    rw [Function.update_of_ne (show (Sum.inr a : I u) ≠ .inl k by simp)]
    cases a <;> rfl

def lift : TM2.Stmt u.tm.Γ u.tm.Λ u.tm.σ → Code u
  | .push k f a => .push (.inl k) (fun v => f v.1) (lift a)
  | .peek k f a => .peek (.inl k) (fun v x => (f v.1 x,none)) (lift a)
  | .pop k f a => .pop (.inl k) (fun v x => (f v.1 x,none)) (lift a)
  | .load f a => .load (fun v => (f v.1,none)) (lift a)
  | .branch f a b => .branch (fun v => f v.1) (lift a) (lift b)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .halt

def embed (z w : List Bool) (c : u.tm.Cfg) : Conf u :=
  ⟨c.l.map Sum.inl, (c.var,none), tapes u c.stk [] [] z w⟩

theorem lift_ok (a : TM2.Stmt u.tm.Γ u.tm.Λ u.tm.σ) (s : Store u) (z w : List Bool) (v : u.tm.σ) :
    TM2.stepAux (lift u a) (v,none) (tapes u s [] [] z w) =
      embed u z w (TM2.stepAux a v s) := by
  induction a generalizing s v with
  | push k f a ih =>
    simp only [lift, TM2.stepAux, updMain]
    exact ih _ _
  | peek k f a ih =>
    simp only [lift, TM2.stepAux]
    exact ih _ _
  | pop k f a ih =>
    simp only [lift, TM2.stepAux, updMain]
    exact ih _ _
  | load f a ih =>
    simp only [lift, TM2.stepAux]
    exact ih _ _
  | branch f a b iha ihb =>
    simp only [lift, TM2.stepAux]
    cases f v
    · exact ihb _ _
    · exact iha _ _
  | goto f => rfl
  | halt => rfl

def clean : Var u := (u.tm.initialState, none)
def next (p : Phase) : Code u := .load (fun _ => clean u) (.goto (fun _ => .inr p))
def get (i : Tape) (yes no : Code u) : Code u :=
  .pop (.inr i) (fun v b => (v.1, b)) (.branch (fun v => v.2.isSome) yes no)
def put (i : Tape) (a : Code u) : Code u :=
  .push (.inr i) (fun v => v.2.getD false) a
def finish : Code u := .load (fun _ => clean u) .halt


def mark (i : Tape) (a : Code u) : Code u := .push (.inr i) (fun _ => false) a
def noBit (a : Code u) : Code u :=
  .push (.inl u.tm.k₁) (fun _ => u.outputAlphabet.invFun false) a

def program : Lab u → Code u
  | .inl l => lift u (u.tm.m l)
  | .inr .header =>
    .pop (.inr .io) (fun v b => (v.1,b))
      (.branch (fun v => v.2.getD false)
        (put u .tmp (.pop (.inr .io) (fun v b => (v.1,b)) (put u .tmp (next u .header))))
        (put u .tmp (next u .start)))
  | .inr .start =>
    get u .io (put u .tmp (mark u .count (next u .fill))) (next u .clear)
  | .inr .fill =>
    get u .saved
      (get u .io (put u .tmp (mark u .count (next u .fill))) (next u .dropTmp))
      (next u .reset)
  | .inr .reset => get u .count (mark u .saved (next u .reset)) (next u .start)
  | .inr .clear => get u .saved (next u .clear) (next u .send)
  | .inr .send =>
    get u .tmp
      (.push (.inl u.tm.k₀) (fun v => u.inputAlphabet.invFun (v.2.getD false)) (next u .send))
      (.load (fun _ => clean u) (.goto (fun _ => .inl u.tm.main)))
  | .inr .dropTmp => get u .tmp (next u .dropTmp) (next u .dropSaved)
  | .inr .dropSaved => get u .saved (next u .dropSaved) (next u .dropCount)
  | .inr .dropCount =>
    get u .count (next u .dropCount) (noBit u (noBit u (noBit u (finish u))))
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin
def machine : FinTM2 where
  K := I u
  k₀ := .inr .io
  k₁ := .inl u.tm.k₁
  Γ := Sym u
  Λ := Lab u
  main := .inr .header
  σ := Var u
  initialState := clean u
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := program u

def guarded : Aux := ⟨machine u, Equiv.refl Bool, u.outputAlphabet⟩
def empty : Store u := fun _ => []
def only (k : u.tm.K) (t : List (u.tm.Γ k)) : Store u := Function.update (empty u) k t
def atPhase (p : Phase) (s : Store u) (x y z w : List Bool) : Conf u :=
  ⟨some (.inr p), clean u, tapes u s x y z w⟩
def last (x : List Bool) : Conf u :=
  ⟨none, clean u, tapes u (empty u) x [] [] []⟩

theorem upOnly (k : u.tm.K) (a b : List (u.tm.Γ k)) :
    Function.update (only u k a) k b = only u k b := by
  simp [only]
theorem onlyAt (k : u.tm.K) (a : List (u.tm.Γ k)) : only u k a k = a := by simp [only]
theorem onlyNil (k : u.tm.K) : only u k [] = empty u := by
  show Function.update (empty u) k (empty u k) = _
  simp
theorem readStack (s : Store u) (x y z w : List Bool) (k : u.tm.K) :
    tapes u s x y z w (.inl k) = s k := rfl

theorem read0 (s : Store u) (x y z w : List Bool) :
    tapes u s x y z w (.inr .io) = x := rfl
theorem upd0 (s : Store u) (x y z w v : List Bool) :
    Function.update (tapes u s x y z w) (.inr .io) v =
    tapes u s v y z w := by
  funext j
  cases j with
  | inl k => exact Function.update_of_ne (by simp) _ _
  | inr j => cases j <;> simp [Function.update, tapes]

theorem read1 (s : Store u) (x y z w : List Bool) :
    tapes u s x y z w (.inr .tmp) = y := rfl
theorem upd1 (s : Store u) (x y z w v : List Bool) :
    Function.update (tapes u s x y z w) (.inr .tmp) v =
    tapes u s x v z w := by
  funext j
  cases j with
  | inl k => exact Function.update_of_ne (by simp) _ _
  | inr j => cases j <;> simp [Function.update, tapes]

theorem read2 (s : Store u) (x y z w : List Bool) :
    tapes u s x y z w (.inr .saved) = z := rfl
theorem upd2 (s : Store u) (x y z w v : List Bool) :
    Function.update (tapes u s x y z w) (.inr .saved) v =
    tapes u s x y v w := by
  funext j
  cases j with
  | inl k => exact Function.update_of_ne (by simp) _ _
  | inr j => cases j <;> simp [Function.update, tapes]

theorem read3 (s : Store u) (x y z w : List Bool) :
    tapes u s x y z w (.inr .count) = w := rfl
theorem upd3 (s : Store u) (x y z w v : List Bool) :
    Function.update (tapes u s x y z w) (.inr .count) v =
    tapes u s x y z v := by
  funext j
  cases j with
  | inl k => exact Function.update_of_ne (by simp) _ _
  | inr j => cases j <;> simp [Function.update, tapes]

abbrev step := TM2.step (program u)
def Run {α : Type} (f : α → Option α) (a b : α) (n : ℕ) :=
  (flip bind f)^[n] (some a) = some b

theorem first {α : Type} {f : α → Option α} {a b c : α} {n : ℕ}
    (h : f a = some b) (k : Run f b c n) : Run f a c (n+1) := by
  unfold Run
  rw [Function.iterate_succ_apply]
  change (flip bind f)^[n] (f a) = _
  rw [h]
  exact k

theorem single {α : Type} {f : α → Option α} {a b : α}
    (h : f a = some b) : Run f a b 1 := h
theorem chain {α : Type} {f : α → Option α} {a b c : α} {n m : ℕ}
    (h : Run f a b n) (k : Run f b c m) : Run f a c (n+m) := by
  unfold Run at *
  rw [Nat.add_comm, Function.iterate_add_apply, h]
  exact k

theorem runLift (a b : u.tm.Cfg) (n : ℕ) (z w : List Bool)
    (h : Run u.tm.step a b n) : Run (step u) (embed u z w a) (embed u z w b) n := by
  induction n generalizing a with
  | zero =>
    have : a = b := Option.some.inj h
    subst a
    rfl
  | succ n ih =>
    rcases a with ⟨_ | l, v, s⟩
    · unfold Run at h
      rw [Function.iterate_succ_apply] at h
      change (flip bind u.tm.step)^[n] none = some b at h
      rw [Function.iterate_fixed (show flip bind u.tm.step none = none from rfl)] at h
      contradiction
    · apply first (b := embed u z w (TM2.stepAux (u.tm.m l) v s))
      · exact congrArg some (lift_ok u (u.tm.m l) s z w v)
      · apply ih
        unfold Run at h
        rw [Function.iterate_succ_apply] at h
        exact h

macro "triangleStep" : tactic => `(tactic|
  simp only [step, atPhase, TM2.step, program, get, put, mark, noBit, next, finish, TM2.stepAux,
    clean, Option.isSome, Option.getD, Option.map, List.head?, List.tail,
    updMain, upd0, upd1, upd2, upd3, readStack, read0, read1, read2, read3,
    onlyAt, upOnly, last, Bool.cond_true, Bool.cond_false])

theorem sendLoop (y z w : List Bool) (l : List (u.tm.Γ u.tm.k₀)) :
    Run (step u) (atPhase u .send (only u u.tm.k₀ l) [] y z w)
      (embed u z w ⟨some u.tm.main, u.tm.initialState,
        only u u.tm.k₀ (y.reverse.map u.inputAlphabet.invFun ++ l)⟩)
      (y.length + 1) := by
  induction y generalizing l with
  | nil =>
    apply single
    triangleStep
    rfl
  | cons a y ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.singleton_append, List.length_cons]
    exact first (by triangleStep) (ih (u.inputAlphabet.invFun a :: l))

theorem init0 (s : List (u.tm.Γ u.tm.k₀)) : initList u.tm s =
    (⟨some u.tm.main, u.tm.initialState, only u u.tm.k₀ s⟩ : u.tm.Cfg) := by
  unfold initList
  congr 1
  funext k
  by_cases hk : k = u.tm.k₀
  · subst k; simp [only]
  · simp [hk,only,empty]

theorem halt0 (s : List (u.tm.Γ u.tm.k₁)) : haltList u.tm s =
    (⟨none, u.tm.initialState, only u u.tm.k₁ s⟩ : u.tm.Cfg) := by
  unfold haltList
  congr 1
  funext k
  by_cases hk : k = u.tm.k₁
  · subst k; simp [only]
  · simp [hk,only,empty]

theorem entry (x : List Bool) : initList (machine u) x =
    atPhase u .header (empty u) x [] [] [] := by
  unfold initList atPhase
  congr 1
  funext k
  change (if h : k = (Sum.inr Tape.io : I u) then _ else _) = _
  cases k with
  | inl a => simp [empty,tapes]
  | inr t => cases t <;> simp [tapes] <;> intro h <;> cases h

def natHeader (bits : List Bool) := bits.flatMap (fun b => [true,b]) ++ [false]

theorem skipHeader (bits x y : List Bool) :
    Run (step u) (atPhase u .header (empty u) (natHeader bits ++ x) y [] [])
      (atPhase u .start (empty u) x ((natHeader bits).reverse ++ y) [] [])
      (bits.length + 1) := by
  induction bits generalizing y with
  | nil =>
    apply single
    simp only [natHeader, List.flatMap_nil, List.nil_append, List.singleton_append, List.reverse_singleton]
    triangleStep
  | cons b bits ih =>
    rw [show natHeader (b::bits) = true :: b :: natHeader bits from rfl]
    simp only [List.cons_append, List.reverse_cons, List.append_assoc,
      List.length_cons]
    exact first (by triangleStep) (ih (b::true::y))

theorem finished (y z : List Bool) :
    Run (step u) (atPhase u .clear (empty u) [] y z [])
      (atPhase u .send (empty u) [] y [] []) (z.length + 1) := by
  induction z with
  | nil => apply single; triangleStep
  | cons a z ih => exact first (by triangleStep) ih

def reject := embed u [] [] (haltList u.tm ([false,false,false].map u.outputAlphabet.invFun))

theorem clearCount (w : List Bool) :
    Run (step u) (atPhase u .dropCount (empty u) [] [] [] w)
      (reject u) (w.length + 1) := by
  induction w with
  | nil =>
    apply single
    rw [reject, halt0]
    triangleStep
    simp only [empty, embed, only, Function.update_idem, Function.update_self]
    rfl
  | cons a w ih => exact first (by triangleStep) ih

theorem clearS (z w : List Bool) :
    Run (step u) (atPhase u .dropSaved (empty u) [] [] z w)
      (atPhase u .dropCount (empty u) [] [] [] w) (z.length + 1) := by
  induction z with
  | nil => apply single; triangleStep
  | cons a z ih => exact first (by triangleStep) ih

theorem clearTmp (y z w : List Bool) :
    Run (step u) (atPhase u .dropTmp (empty u) [] y z w)
      (atPhase u .dropSaved (empty u) [] [] z w) (y.length + 1) := by
  induction y with
  | nil => apply single; triangleStep
  | cons a y ih => exact first (by triangleStep) ih

theorem emptyAll (y z w : List Bool) :
    Run (step u) (atPhase u .dropTmp (empty u) [] y z w)
      (reject u) (y.length + 1 + (z.length + 1) + (w.length + 1)) :=
  chain (chain (clearTmp u y z w) (clearS u z w)) (clearCount u w)

def tally (r : ℕ) := List.replicate r false
theorem tally_succ (r : ℕ) : tally (r+1) = false :: tally r := List.replicate_succ
theorem tally_len (r : ℕ) : (tally r).length = r := List.length_replicate

theorem resetLoop (x y : List Bool) (r m : ℕ) :
    Run (step u) (atPhase u .reset (empty u) x y (tally r) (tally m))
      (atPhase u .start (empty u) x y (tally (r+m)) []) (m+1) := by
  induction m generalizing r with
  | zero =>
    apply single
    rw [show tally 0 = [] from rfl, Nat.add_zero]
    triangleStep
  | succ m ih =>
    rw [tally_succ m, show r + m.succ = r+1+m by omega]
    apply first _ (ih (r+1))
    rw [tally_succ r]
    triangleStep

theorem fillFull (part x y : List Bool) (m : ℕ) :
    Run (step u) (atPhase u .fill (empty u) (part ++ x) y (tally part.length) (tally m))
      (atPhase u .reset (empty u) x (part.reverse ++ y) [] (tally (m+part.length)))
      (part.length + 1) := by
  induction part generalizing y m with
  | nil =>
    apply single
    simp only [List.length_nil, List.reverse_nil, List.nil_append, Nat.add_zero, show tally 0 = [] from rfl]
    triangleStep
  | cons a part ih =>
    simp only [List.length_cons, List.cons_append, List.reverse_cons, List.append_assoc]
    rw [tally_succ part.length, show m+(part.length+1) = m+1+part.length by omega]
    apply first _ (ih (a::y) (m+1))
    rw [tally_succ m]
    triangleStep

theorem fillShort (x y : List Bool) (k m : ℕ) :
    Run (step u) (atPhase u .fill (empty u) x y (tally (x.length + k + 1)) (tally m))
      (atPhase u .dropTmp (empty u) [] (x.reverse ++ y) (tally k) (tally (m + x.length)))
      (x.length + 1) := by
  induction x generalizing y m with
  | nil =>
    apply single
    simp only [List.length_nil, List.reverse_nil, List.nil_append, Nat.add_zero, Nat.zero_add, tally_succ k]
    triangleStep
  | cons a x ih =>
    simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [tally_succ (x.length+1+k), show m+(x.length+1) = m+1+x.length by omega,
      show x.length+1+k = x.length+k+1 by omega]
    apply first _ (ih (a::y) (m+1))
    rw [tally_succ m]
    triangleStep

def tri (n : ℕ) := (n+1)*n/2
theorem tri_step (n : ℕ) : tri (n+1) = tri n + (n+1) := by
  unfold tri
  have he : (n+1+1)*(n+1) = (n+1)*n + 2*(n+1) := by ring
  omega

theorem triStrict : StrictMono tri := strictMono_nat_of_lt_succ fun n => by rw [tri_step]; omega
def valid (r l : ℕ) : Prop := ∃ n, tri n = tri r + l
theorem gap (r l : ℕ) (hp : 0 < l) (hs : l ≤ r) : ¬valid r l := by
  rintro ⟨n, he⟩
  by_cases hn : n ≤ r
  · have := triStrict.monotone hn
    omega
  · have := triStrict.monotone (show r+1 ≤ n by omega)
    rw [tri_step] at this
    omega

open Classical in
noncomputable def destination (r : ℕ) (x y : List Bool) :=
  if valid r x.length then atPhase u .send (empty u) [] (x.reverse ++ y) [] []
  else reject u

theorem scan (x y : List Bool) (r : ℕ) :
    ∃ n ≤ 8 * x.length + y.length + 2 * r + 6, Run (step u)
      (atPhase u .start (empty u) x y (tally r) []) (destination u r x y) n := by
  induction x using WellFounded.induction (measure (List.length (α := Bool))).wf generalizing y r with
  | h x ih =>
    cases x with
    | nil =>
      have yes : valid r ([] : List Bool).length := ⟨r, rfl⟩
      rw [destination, ite_eq_left yes, List.reverse_nil, List.nil_append]
      refine ⟨(tally r).length + 1 + 1, ?_, first ?_ (finished u y (tally r))⟩
      · rw [tally_len]; omega
      · triangleStep
    | cons a x =>
      have beginStep : step u (atPhase u .start (empty u) (a::x) y (tally r) []) =
          some (atPhase u .fill (empty u) x (a::y) (tally r) (tally 1)) := by
        rw [show tally 1 = [false] from rfl]
        triangleStep
      by_cases complete : r ≤ x.length
      · let front := x.take r
        let rest := x.drop r
        have hf : front.length = r := by simp [front, Nat.min_eq_left complete]
        have hr : rest.length = x.length - r := List.length_drop
        have join : front ++ rest = x := List.take_append_drop _ _
        have short : rest.length < (a::x).length := by rw [List.length_cons]; omega
        obtain ⟨n, hn, tailRun⟩ := ih rest short (front.reverse ++ a::y) (r+1)
        have eq : destination u r (a::x) y =
            destination u (r+1) rest (front.reverse ++ a::y) := by
          have he : valid r (a::x).length ↔ valid (r+1) rest.length := by
            unfold valid
            rw [List.length_cons, tri_step, show tri r + (x.length + 1) =
              tri r + (r+1) + rest.length by omega]
          unfold destination
          have hc : (a::x).reverse ++ y = rest.reverse ++ (front.reverse ++ a::y) := by
            conv => lhs; rw [← join]
            simp [List.reverse_append, List.append_assoc]
          by_cases hv : valid r (a::x).length
          · rw [ite_eq_left hv, ite_eq_left (he.mp hv), hc]
          · rw [ite_eq_right hv, ite_eq_right (mt he.mpr hv)]
        have hfill := fillFull u front rest (a::y) 1
        rw [join, hf, show 1 + r = r+1 by omega] at hfill
        have reset := resetLoop u rest (front.reverse ++ a::y) 0 (r+1)
        rw [Nat.zero_add, show tally 0 = [] from rfl] at reset
        rw [eq]
        have hw := chain (chain (first beginStep hfill) reset) tailRun
        simp only [List.length_append, List.length_reverse, List.length_cons, hf] at hn
        rw [List.length_cons]
        exact ⟨_, by omega, hw⟩
      · have no := gap r (a::x).length (by simp) (by simp; omega)
        obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show x.length+1 ≤ r by omega)
        have fail := fillShort u x (a::y) k 1
        rw [show x.length+k+1 = r by omega] at fail
        have hw := chain (first beginStep fail)
          (emptyAll u (x.reverse ++ a::y) (tally k) (tally (1+x.length)))
        rw [destination, ite_eq_right no]
        refine ⟨_, ?_, hw⟩
        simp only [List.length_append, List.length_reverse, List.length_cons, tally_len]
        omega

theorem badHalt : reject u =
    haltList (machine u) ([false,false,false].map u.outputAlphabet.invFun) := by
  rw [reject, halt0]
  unfold haltList embed
  congr 1
  funext k
  change _ = (if h : k = (Sum.inl u.tm.k₁ : I u) then _ else _)
  cases k with
  | inl a =>
    by_cases ha : a = u.tm.k₁
    · subst a; simp [tapes, only]
    · simp [ha, tapes, only, empty]
  | inr t => cases t <;> simp [tapes]

theorem doneHalt (l : List (u.tm.Γ u.tm.k₁)) :
    embed u [] [] (haltList u.tm l) = haltList (machine u) l := by
  rw [halt0]
  unfold haltList embed
  congr 1
  funext k
  change _ = (if h : k = (Sum.inl u.tm.k₁ : I u) then _ else _)
  cases k with
  | inl a =>
    by_cases ha : a = u.tm.k₁
    · subst a; simp [tapes, only]
    · simp [ha, tapes, only, empty]
  | inr t => cases t <;> simp [tapes]

theorem headerCost (bits : List Bool) : bits.length + 1 ≤ (natHeader bits).length := by
  induction bits with
  | nil => exact le_rfl
  | cons b bs ih =>
    rw [show natHeader (b::bs) = true :: b :: natHeader bs from rfl]
    simp only [List.length_cons]
    omega

theorem parseRun (bits x : List Bool) :
    ∃ n ≤ 10 * ((natHeader bits ++ x).length + 1), Run (step u)
      (initList (machine u) (natHeader bits ++ x)) (destination u 0 x (natHeader bits).reverse) n := by
  have one := skipHeader u bits x []
  rw [List.append_nil] at one
  obtain ⟨n, hn, two⟩ := scan u x (natHeader bits).reverse 0
  rw [show tally 0 = [] from rfl] at two
  rw [entry]
  refine ⟨_, ?_, chain one two⟩
  have := headerCost bits
  rw [List.length_reverse] at hn
  rw [List.length_append]
  omega

def tmCost (c n : ℕ) := (11+c) * (n+1)^(11+c)
theorem costCap (c n : ℕ) : 11*(n+1) + c*(n+1)^c ≤ tmCost c n := by
  have one : n+1 ≤ (n+1)^(11+c) := by
    simpa using Nat.pow_le_pow_right (show 0 < n+1 by omega) (show 1 ≤ 11+c by omega)
  have c1 := Nat.pow_le_pow_right (show 0 < n+1 by omega) (show c ≤ 11+c by omega)
  unfold tmCost
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ one) (Nat.mul_le_mul_left _ c1)

theorem validRun (bits x y : List Bool) (c : ℕ) (hx : valid 0 x.length)
    (h : Nonempty (TM2OutputsInTime u.tm ((natHeader bits ++ x).map u.inputAlphabet.invFun)
       (some (y.map u.outputAlphabet.invFun)) (c * ((natHeader bits ++ x).length+1)^c))) :
    Nonempty (TM2OutputsInTime (machine u) (natHeader bits ++ x)
      (some (y.map u.outputAlphabet.invFun)) (tmCost c (natHeader bits ++ x).length)) := by
  obtain ⟨n, hn, hscan⟩ := parseRun u bits x
  rw [destination, ite_eq_left hx, ← List.reverse_append] at hscan
  have send := sendLoop u (natHeader bits ++ x).reverse [] [] []
  simp only [onlyNil, List.reverse_reverse, List.append_nil, List.length_reverse] at send
  obtain ⟨⟨⟨m, hm⟩, ht⟩⟩ := h
  have hm' : Run u.tm.step (initList u.tm ((natHeader bits ++ x).map u.inputAlphabet.invFun))
      (haltList u.tm (y.map u.outputAlphabet.invFun)) m := hm
  have finalRun := runLift u _ _ _ [] [] hm'
  rw [init0, doneHalt] at finalRun
  have all := chain (chain hscan send) finalRun
  refine ⟨⟨⟨_, all⟩, ?_⟩⟩
  have lt : m ≤ c * ((natHeader bits ++ x).length+1)^c := ht
  change n + ((natHeader bits ++ x).length+1) + m ≤ _
  exact Nat.le_trans (by omega) (costCap c (natHeader bits ++ x).length)

theorem invalidRun (bits x : List Bool) (c : ℕ) (hx : ¬valid 0 x.length) :
    Nonempty (TM2OutputsInTime (machine u) (natHeader bits ++ x)
      (some ([false,false,false].map u.outputAlphabet.invFun)) (tmCost c (natHeader bits ++ x).length)) := by
  obtain ⟨n, hn, out⟩ := parseRun u bits x
  rw [destination, ite_eq_right hx, badHalt] at out
  refine ⟨⟨⟨n, out⟩, ?_⟩⟩
  change n ≤ _
  exact Nat.le_trans (by omega) (costCap c (natHeader bits ++ x).length)

abbrev IndexGraph := Σ n : ℕ, (Fin ((n+1)*n/2) → Bool)
def serialize (d : IndexGraph × ℕ) := (List.ofFn d.1.2, d.2)
theorem representation (p : List Bool × ℕ) : (∃ d, serialize d = p) ↔ valid 0 p.1.length := by
  constructor
  · rintro ⟨⟨⟨n,s⟩,k⟩, rfl⟩
    refine ⟨n, ?_⟩
    simp [serialize,tri]
  · rintro ⟨n,hn⟩
    have hl : tri n = p.1.length := hn.trans (Nat.zero_add _)
    have hs : ∃ s : Fin (tri n) → Bool, List.ofFn s = p.1 := by
      rw [hl]
      exact ⟨p.1.get, List.ofFn_get p.1⟩
    obtain ⟨s,hs⟩ := hs
    exact ⟨(⟨n,s⟩,p.2), Prod.ext hs rfl⟩

theorem uniqueRepresentation : Function.Injective serialize := by
  rintro ⟨⟨a,s⟩,k⟩ ⟨⟨b,t⟩,l⟩ he
  have h : List.ofFn s = List.ofFn t := congrArg Prod.fst he
  have kl : k = l := congrArg Prod.snd he
  have size := congrArg List.length h
  rw [List.length_ofFn, List.length_ofFn] at size
  have hab : a = b := triStrict.injective size
  subst b
  have st := List.ofFn_injective h
  subst t
  subst l
  rfl

end TriangleLift

open TriangleLift
set_option backward.isDefEq.respectTransparency false in
theorem OG.S862de04ea9082e749c4475bf2ae80367 :
let enc := fun p : List Bool × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.2 ++ p.1;
let Graph := Σ n : ℕ, (Fin ((n + 1) * n / 2) → Bool);
let pack := fun d : Graph × ℕ => (List.ofFn d.1.2, d.2);
let code := fun d : Graph × ℕ => enc (pack d);
∀ (g : Graph × ℕ → Graph × ℕ) (c : ℕ),
  PEqualNP.CircuitLowerBounds.ComputableWithin code code g (fun d => c * ((code d).length + 1)^c) →
  ∃ (h : List Bool × ℕ → List Bool × ℕ) (e : ℕ),
    PEqualNP.CircuitLowerBounds.ComputableWithin enc enc h (fun p => e * ((enc p).length + 1)^e) ∧
    (∀ d, h (pack d) = pack (g d)) ∧
    ∀ p, (¬ ∃ d, pack d = p) → h p = ([false, false], 0) := by
  intro enc Graph pack code g c poly
  obtain ⟨u, hu⟩ := poly
  classical
  let h (p : List Bool × ℕ) :=
    if hp : ∃ d, pack d = p then pack (g (Classical.choose hp)) else ([false,false],0)
  have onGraph (d : Graph × ℕ) : h (pack d) = pack (g d) := by
    have ex : ∃ z, pack z = pack d := ⟨d,rfl⟩
    have eq : Classical.choose ex = d := uniqueRepresentation (Classical.choose_spec ex)
    dsimp only [h]
    rw [dite_eq_left ex, eq]
  have onOther (p : List Bool × ℕ) (bad : ¬ ∃ d, pack d = p) : h p = ([false,false],0) := by
    dsimp only [h]
    rw [dite_eq_right bad]
  refine ⟨h, 11+c, ⟨guarded u, ?_⟩, onGraph, onOther⟩
  intro p
  change Nonempty (Turing.TM2OutputsInTime (machine u) ((enc p).map id)
    (some ((enc (h p)).map u.outputAlphabet.invFun)) (tmCost c (enc p).length))
  rw [List.map_id]
  by_cases ex : ∃ d, pack d = p
  · obtain ⟨d, rfl⟩ := ex
    rw [onGraph]
    have validGraph : valid 0 (pack d).1.length :=
      (representation (pack d)).mp ⟨d,rfl⟩
    exact validRun u (Nat.bits (pack d).2) (pack d).1 (code (g d)) c validGraph (hu d)
  · rw [onOther p ex]
    have invalid : ¬ valid 0 p.1.length := mt (representation p).mpr ex
    exact invalidRun u (Nat.bits p.2) p.1 c invalid
