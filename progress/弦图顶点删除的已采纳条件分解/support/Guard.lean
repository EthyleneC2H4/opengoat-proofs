import Mathlib
import PEqualNP.Defs.CircuitLowerBounds

-- Select the shorter result of a polynomial-time transducer; ties preserve the input.
namespace LengthGuard
open Turing
set_option backward.isDefEq.respectTransparency false

inductive Tape | io | tmp | saved | count deriving DecidableEq, Fintype
inductive Phase | copy | send | collect | discardX | clear | discardY | giveX | giveY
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
  | .halt => .goto (fun _ => .inr .collect)

def embed (z w : List Bool) (c : u.tm.Cfg) : Conf u :=
  ⟨some (c.l.elim (.inr .collect) Sum.inl), (c.var,none), tapes u c.stk [] [] z w⟩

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

def program : Lab u → Code u
  | .inl l => lift u (u.tm.m l)
  | .inr .copy =>
    get u .io (put u .tmp (put u .saved (put u .count (next u .copy)))) (next u .send)
  | .inr .send =>
    get u .tmp
      (.push (.inl u.tm.k₀) (fun v => u.inputAlphabet.invFun (v.2.getD false)) (next u .send))
      (.load (fun _ => clean u) (.goto (fun _ => .inl u.tm.main)))
  | .inr .collect =>
    .pop (.inl u.tm.k₁) (fun v b => (v.1, b.map u.outputAlphabet))
      (.branch (fun v => v.2.isSome)
        (put u .tmp (.pop (.inr .count) (fun v _ => v) (next u .collect)))
        (.peek (.inr .count) (fun v b => (v.1, b))
          (.branch (fun v => v.2.isSome) (next u .discardX) (next u .discardY))))
  | .inr .discardX => get u .saved (next u .discardX) (next u .clear)
  | .inr .clear => get u .count (next u .clear) (next u .giveY)
  | .inr .discardY => get u .tmp (next u .discardY) (next u .giveX)
  | .inr .giveX => get u .saved (put u .io (next u .giveX)) (finish u)
  | .inr .giveY => get u .tmp (put u .io (next u .giveY)) (finish u)

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin
def machine : FinTM2 where
  K := I u
  k₀ := .inr .io
  k₁ := .inr .io
  Γ := Sym u
  Λ := Lab u
  main := .inr .copy
  σ := Var u
  initialState := clean u
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := program u

def guarded : Aux := ⟨machine u, Equiv.refl Bool, Equiv.refl Bool⟩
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

macro "machineStep" : tactic => `(tactic|
  simp only [step, atPhase, TM2.step, program, get, put, next, finish, TM2.stepAux,
    clean, Option.isSome, Option.getD, Option.map, List.head?, List.tail,
    updMain, upd0, upd1, upd2, upd3, readStack, read0, read1, read2, read3,
    onlyAt, upOnly, last, Bool.cond_true, Bool.cond_false])

theorem copyLoop (x y z w : List Bool) :
    Run (step u) (atPhase u .copy (empty u) x y z w)
      (atPhase u .send (empty u) [] (x.reverse ++ y) (x.reverse ++ z) (x.reverse ++ w))
      (x.length + 1) := by
  induction x generalizing y z w with
  | nil =>
    simp only [List.reverse_nil, List.nil_append]
    apply single
    machineStep
  | cons a x ih =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact first (by machineStep) (ih (a::y) (a::z) (a::w))

theorem sendLoop (y z w : List Bool) (l : List (u.tm.Γ u.tm.k₀)) :
    Run (step u) (atPhase u .send (only u u.tm.k₀ l) [] y z w)
      (embed u z w ⟨some u.tm.main, u.tm.initialState,
        only u u.tm.k₀ (y.reverse.map u.inputAlphabet.invFun ++ l)⟩)
      (y.length + 1) := by
  induction y generalizing l with
  | nil =>
    apply single
    machineStep
    rfl
  | cons a y ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.singleton_append, List.length_cons]
    exact first (by machineStep) (ih (u.inputAlphabet.invFun a :: l))

def choose (w : List Bool) : Phase := if w.isEmpty then .discardY else .discardX

theorem collectLoop (l : List (u.tm.Γ u.tm.k₁)) (y z w : List Bool) :
    Run (step u) (atPhase u .collect (only u u.tm.k₁ l) [] y z w)
      (atPhase u (choose (w.drop l.length)) (empty u) []
        (l.reverse.map u.outputAlphabet ++ y) z (w.drop l.length))
      (l.length + 1) := by
  induction l generalizing y w with
  | nil =>
    apply single
    cases w <;> machineStep <;> rw [onlyNil] <;> rfl
  | cons a l ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.singleton_append, List.length_cons]
    have eq : w.drop (l.length+1) = w.tail.drop l.length := by cases w <;> simp
    rw [eq]
    exact first (by machineStep) (ih (u.outputAlphabet a :: y) w.tail)

theorem throwX (y z w : List Bool) :
    Run (step u) (atPhase u .discardX (empty u) [] y z w)
      (atPhase u .clear (empty u) [] y [] w) (z.length + 1) := by
  induction z with
  | nil => apply single; machineStep
  | cons a z ih => exact first (by machineStep) ih

theorem clearLoop (y w : List Bool) :
    Run (step u) (atPhase u .clear (empty u) [] y [] w)
      (atPhase u .giveY (empty u) [] y [] []) (w.length + 1) := by
  induction w with
  | nil => apply single; machineStep
  | cons a w ih => exact first (by machineStep) ih

theorem throwY (y z : List Bool) :
    Run (step u) (atPhase u .discardY (empty u) [] y z [])
      (atPhase u .giveX (empty u) [] [] z []) (y.length + 1) := by
  induction y with
  | nil => apply single; machineStep
  | cons a y ih => exact first (by machineStep) ih

theorem restoreX (x z : List Bool) :
    Run (step u) (atPhase u .giveX (empty u) x [] z [])
      (last u (z.reverse ++ x)) (z.length + 1) := by
  induction z generalizing x with
  | nil => apply single; machineStep; rfl
  | cons a z ih =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact first (by machineStep) (ih (a :: x))

theorem restoreY (x y : List Bool) :
    Run (step u) (atPhase u .giveY (empty u) x y [] [])
      (last u (y.reverse ++ x)) (y.length + 1) := by
  induction y generalizing x with
  | nil => apply single; machineStep; rfl
  | cons a y ih =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact first (by machineStep) (ih (a :: x))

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
    atPhase u .copy (empty u) x [] [] [] := by
  unfold initList atPhase
  congr 1
  funext k
  change (if h : k = (Sum.inr Tape.io : I u) then _ else _) = _
  cases k with
  | inl a => simp [empty,tapes]
  | inr t => cases t <;> simp [tapes] <;> intro h <;> cases h

theorem exit (x : List Bool) : haltList (machine u) x = last u x := by
  unfold haltList last
  congr 1
  funext k
  change (if h : k = (Sum.inr Tape.io : I u) then _ else _) = _
  cases k with
  | inl a => simp [empty,tapes]
  | inr t => cases t <;> simp [tapes] <;> intro h <;> cases h

theorem startRun (x : List Bool) :
    Run (step u) (initList (machine u) x)
      (embed u x.reverse x.reverse (initList u.tm (x.map u.inputAlphabet.invFun)))
      (x.length+1+(x.length+1)) := by
  have one := copyLoop u x [] [] []
  have two := sendLoop u x.reverse x.reverse x.reverse []
  simp only [List.append_nil] at one
  simp only [onlyNil, List.reverse_reverse, List.append_nil, List.length_reverse] at two
  rw [entry, init0]
  exact chain one two

def shorter (x y : List Bool) := if y.length < x.length then y else x

theorem finishRun (x y : List Bool) :
    ∃ n ≤ 2 * x.length + 2 * y.length + 4, Run (step u)
      (embed u x.reverse x.reverse (haltList u.tm (y.map u.outputAlphabet.invFun)))
      (last u (shorter x y)) n := by
  rw [halt0]
  have readY := collectLoop u (y.map u.outputAlphabet.invFun) [] x.reverse x.reverse
  have inv : (y.map u.outputAlphabet.invFun).reverse.map u.outputAlphabet = y.reverse := by
    rw [List.map_reverse, List.map_map]
    simp
  rw [inv, List.append_nil, List.length_map] at readY
  let rest := x.reverse.drop y.length
  have len : rest.length = x.length - y.length := by simp [rest]
  by_cases h : y.length < x.length
  · have hne : rest.isEmpty = false := by
      cases hx : rest with
      | nil => rw [hx] at len; simp at len; omega
      | cons b r => rfl
    have mode : choose rest = .discardX := by simp [choose, hne]
    rw [show choose (x.reverse.drop y.length) = .discardX from mode] at readY
    have done := chain (chain (chain readY (throwX u y.reverse x.reverse rest))
      (clearLoop u y.reverse rest)) (restoreY u [] y.reverse)
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at done
    rw [shorter, ite_eq_left h]
    exact ⟨_, by omega, done⟩
  · have hr : x.reverse.drop y.length = [] :=
      List.drop_eq_nil_of_le (by rw [List.length_reverse]; omega)
    rw [hr, show choose [] = .discardY from rfl] at readY
    have done := chain (chain readY (throwY u y.reverse x.reverse)) (restoreX u [] x.reverse)
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at done
    rw [shorter, ite_eq_right h]
    exact ⟨_, by omega, done⟩

-- A finite program has a uniform bound on the pushes in one transition.
def pushes : TM2.Stmt u.tm.Γ u.tm.Λ u.tm.σ → ℕ
  | .push _ _ a => pushes a + 1
  | .peek _ _ a => pushes a
  | .pop _ _ a => pushes a
  | .load _ a => pushes a
  | .branch _ a b => max (pushes a) (pushes b)
  | .goto _ => 0
  | .halt => 0

theorem lengthStep (a : TM2.Stmt u.tm.Γ u.tm.Λ u.tm.σ)
    (s : Store u) (v : u.tm.σ) (j : u.tm.K) :
    ((TM2.stepAux a v s).stk j).length ≤ (s j).length + pushes u a := by
  induction a generalizing s v with
  | push k f a ih =>
    simp only [TM2.stepAux, pushes]
    refine (ih _ _).trans ?_
    by_cases hk : j = k
    · subst j; rw [Function.update_self, List.length_cons]; omega
    · rw [Function.update_of_ne hk]; omega
  | peek k f a ih =>
    simp only [TM2.stepAux, pushes]
    exact ih _ _
  | pop k f a ih =>
    simp only [TM2.stepAux, pushes]
    refine (ih _ _).trans ?_
    by_cases hk : j = k
    · subst j; rw [Function.update_self, List.length_tail]; omega
    · rw [Function.update_of_ne hk]
  | load f a ih =>
    simp only [TM2.stepAux, pushes]
    exact ih _ _
  | branch f a b iha ihb =>
    simp only [TM2.stepAux, pushes]
    cases f v
    · exact (ihb _ _).trans (Nat.add_le_add_left (Nat.le_max_right _ _) _)
    · exact (iha _ _).trans (Nat.add_le_add_left (Nat.le_max_left _ _) _)
  | goto f => exact le_rfl
  | halt => exact le_rfl

def width := Finset.univ.sup (fun i => pushes u (u.tm.m i))

theorem growth (a b : u.tm.Cfg) (n : ℕ) (j : u.tm.K)
    (h : Run u.tm.step a b n) :
    (b.stk j).length ≤ (a.stk j).length + n * width u := by
  induction n generalizing a with
  | zero =>
    have eq : a = b := Option.some.inj h
    simp [eq]
  | succ n ih =>
    unfold Run at h
    rw [Function.iterate_succ_apply] at h
    rcases a with ⟨_ | l, v, s⟩
    · change (flip bind u.tm.step)^[n] none = some b at h
      rw [Function.iterate_fixed (show flip bind u.tm.step none = none from rfl)] at h
      contradiction
    · have h1 := ih (TM2.stepAux (u.tm.m l) v s) h
      have h2 := lengthStep u (u.tm.m l) s v j
      have h3 : pushes u (u.tm.m l) ≤ width u :=
        Finset.le_sup (f := fun i => pushes u (u.tm.m i)) (Finset.mem_univ l)
      change (b.stk j).length ≤ (s j).length + (n+1) * width u
      rw [Nat.succ_mul]
      omega

theorem simulation (x y : List Bool) (t : ℕ)
    (h : Nonempty (TM2OutputsInTime u.tm (x.map u.inputAlphabet.invFun)
      (some (y.map u.outputAlphabet.invFun)) t)) :
    Nonempty (TM2OutputsInTime (machine u) x (some (shorter x y))
      (6 * (x.length + 1) + (2 * width u + 1) * t)) := by
  obtain ⟨⟨⟨m, hrun⟩, hle⟩⟩ := h
  have orig : Run u.tm.step (initList u.tm (x.map u.inputAlphabet.invFun))
      (haltList u.tm (y.map u.outputAlphabet.invFun)) m := hrun
  have hm : m ≤ t := hle
  have out : y.length ≤ x.length + t * width u := by
    have cnt := growth u _ _ _ u.tm.k₁ orig
    rw [init0, halt0] at cnt
    simp only [onlyAt, List.length_map] at cnt
    have hin : (only u u.tm.k₀ (x.map u.inputAlphabet.invFun) u.tm.k₁).length ≤ x.length := by
      by_cases hk : u.tm.k₁ = u.tm.k₀
      · rw [show (only u u.tm.k₀ (x.map u.inputAlphabet.invFun) u.tm.k₁).length =
          (only u u.tm.k₀ (x.map u.inputAlphabet.invFun) u.tm.k₀).length from
          congrArg (fun k => (only u u.tm.k₀ (x.map u.inputAlphabet.invFun) k).length) hk]
        rw [onlyAt, List.length_map]
      · simp [only, hk, empty]
    exact cnt.trans (Nat.add_le_add hin (Nat.mul_le_mul_right _ hm))
  obtain ⟨n, hn, finalRun⟩ := finishRun u x y
  have mid := runLift u _ _ _ x.reverse x.reverse orig
  have total := chain (chain (startRun u x) mid) finalRun
  rw [← exit] at total
  refine ⟨⟨⟨x.length+1+(x.length+1)+m+n, total⟩, ?_⟩⟩
  change x.length+1+(x.length+1)+m+n ≤ 6 * (x.length + 1) + (2 * width u + 1) * t
  nlinarith

theorem cap (e n : ℕ) :
    let c := 6 + (2 * width u + 1) * e + e
    6 * (n+1) + (2 * width u + 1) * (e * (n+1)^e) ≤ c * (n+1)^c := by
  intro c
  have he : e ≤ c := by dsimp [c]; omega
  have one : 1 ≤ c := by dsimp [c]; omega
  have le1 : n+1 ≤ (n+1)^c := by
    simpa using Nat.pow_le_pow_right (show 0 < n+1 by omega) one
  have le2 := Nat.pow_le_pow_right (show 0 < n+1 by omega) he
  rw [← Nat.mul_assoc (2 * width u + 1)]
  apply (Nat.add_le_add (Nat.mul_le_mul_left 6 le1)
    (Nat.mul_le_mul_left ((2 * width u + 1) * e) le2)).trans
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by dsimp [c]; omega)
end LengthGuard

open LengthGuard

set_option backward.isDefEq.respectTransparency false in
theorem guarded_computable :
let enc := fun p : List Bool × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.2 ++ p.1;
∀ (h : List Bool × ℕ → List Bool × ℕ) (e : ℕ),
  PEqualNP.CircuitLowerBounds.ComputableWithin enc enc h (fun p => e * ((enc p).length + 1)^e) →
  ∃ c : ℕ, PEqualNP.CircuitLowerBounds.ComputableWithin enc enc
    (fun p => if (enc (h p)).length < (enc p).length then h p else p)
    (fun p => c * ((enc p).length + 1)^c) := by
  intro enc h e poly
  obtain ⟨u, hu⟩ := poly
  refine ⟨6 + (2 * width u + 1) * e + e, guarded u, ?_⟩
  intro p
  have test := simulation u (enc p) (enc (h p)) _ (hu p)
  obtain ⟨⟨run, bound⟩⟩ := test
  change Nonempty (Turing.TM2OutputsInTime (machine u)
    ((enc p).map id)
    (some ((enc (if (enc (h p)).length < (enc p).length then h p else p)).map id)) _)
  rw [List.map_id, List.map_id]
  have select : enc (if (enc (h p)).length < (enc p).length then h p else p) =
      shorter (enc p) (enc (h p)) := by unfold shorter; split <;> rfl
  rw [select]
  exact ⟨⟨run, Nat.le_trans bound (cap u e (enc p).length)⟩⟩
