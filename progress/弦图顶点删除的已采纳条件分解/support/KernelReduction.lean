import Mathlib
import PEqualNP.Defs.CircuitLowerBounds
import OG.S5b5e2b55904473707082bfc9f00014bd

-- Formalized with Codex assistance. Graph algorithms remain hypotheses.
-- The two interfaces follow the roles of Theorems 2 and 1 of Jansen and
-- Pilipczuk, Approximation and Kernelization for Chordal Vertex Deletion.
-- Composition comes from the accepted OpenGoat theorem c07e0f4c02c9.
set_option backward.isDefEq.respectTransparency false
namespace GraphKernel
open PEqualNP.CircuitLowerBounds

abbrev Graph := Σ n : ℕ, (Fin ((n + 1) * n / 2) → Bool)
abbrev Input := Graph × ℕ
def code (d : Input) := encodeNat d.2 ++ List.ofFn d.1.2
def noHole (v : ℕ) (bits : List Bool) (S : Finset (Fin v)) : Prop :=
  ∀ (m : ℕ) (c : Fin m → Fin v), 4 ≤ m → Function.Injective c → (∀ i : Fin m, c i ∉ S) → ¬ (∀ i j : Fin m, ((((c i : ℕ) < (c j : ℕ) ∧ bits.getD ((c j : ℕ) * ((c j : ℕ) - 1) / 2 + (c i : ℕ)) false = true) ∨ ((c j : ℕ) < (c i : ℕ) ∧ bits.getD ((c i : ℕ) * ((c i : ℕ) - 1) / 2 + (c j : ℕ)) false = true)) ↔ (((i : ℕ) + 1) % m = (j : ℕ) ∨ ((j : ℕ) + 1) % m = (i : ℕ))))
def leaves (d : Input) (S : Finset (Fin (d.1.1+1))) :=
  noHole (d.1.1+1) (List.ofFn d.1.2) S
def good (d : Input) := ∃ S, S.card ≤ d.2 ∧ leaves d S

abbrev Middle := Option (Σ d : Input, Finset (Fin (d.1.1+1)))
def middleCode : Middle → List Bool
  | none => [false]
  | some ⟨d,S⟩ => true :: (encodeNat d.1.1 ++ code d ++ List.ofFn fun i => decide (i ∈ S))

-- A chordless four-cycle at budget zero encodes a negative instance.
def square : Input := (⟨3, ![true,false,true,true,false,true]⟩,0)
theorem square_no : ¬ good square := by
  rintro ⟨S, h, hS⟩
  have he : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  subst S
  apply hS 4 (fun i => i) (by decide) (fun _ _ h => h) (fun i => Finset.notMem_empty i)
  decide

theorem poly_bound (p : Polynomial ℕ) : ∃ c : ℕ, ∀ n, p.eval n ≤ c * (n+1)^c := by
  induction p using Polynomial.induction_on' with
  | monomial k a =>
    refine ⟨a+k, fun n => ?_⟩
    rw [Polynomial.eval_monomial]
    exact Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (Nat.le_succ n) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a+b, fun n => ?_⟩
    rw [Polynomial.eval_add, Nat.add_mul]
    exact Nat.add_le_add ((ha n).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))
      ((hb n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))

def identifies (d : Input) (p : Middle) (h : ℕ → ℕ) : Prop :=
  (p = none ∧ ¬good d) ∨
    ∃ S, p = some ⟨d,S⟩ ∧ leaves d S ∧ S.card ≤ h d.2

def Modulator : Prop :=
  ∃ (f : Input → Middle) (h : ℕ → ℕ),
    Nonempty (Turing.TM2ComputableInPolyTime code middleCode f) ∧
    ∀ d, identifies d (f d) h

def Reduce : Prop :=
  ∃ (g : Middle → Input) (b : ℕ → ℕ → ℕ),
    Nonempty (Turing.TM2ComputableInPolyTime middleCode code g) ∧
    g none = square ∧
    ∀ d S, leaves d S →
      let out := g (some ⟨d,S⟩)
      (good d ↔ good out) ∧ out.2 ≤ d.2 ∧ out.1.1 ≤ b d.2 S.card
end GraphKernel

open GraphKernel
theorem kernel_of_modulator (find : Modulator) (reduce : Reduce) :
let enc := fun p : List Bool × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.2 ++ p.1;
let Graph := Σ n : ℕ, (Fin ((n + 1) * n / 2) → Bool);
let pack := fun d : Graph × ℕ => (List.ofFn d.1.2, d.2);
let code := fun d : Graph × ℕ => enc (pack d);
let OK := fun (v : ℕ) (bits : List Bool) (k : ℕ) => ∃ S : Finset (Fin v), S.card ≤ k ∧ ∀ (m : ℕ) (c : Fin m → Fin v), 4 ≤ m → Function.Injective c → (∀ i : Fin m, c i ∉ S) → ¬ (∀ i j : Fin m, ((((c i : ℕ) < (c j : ℕ) ∧ bits.getD ((c j : ℕ) * ((c j : ℕ) - 1) / 2 + (c i : ℕ)) false = true) ∨ ((c j : ℕ) < (c i : ℕ) ∧ bits.getD ((c i : ℕ) * ((c i : ℕ) - 1) / 2 + (c j : ℕ)) false = true)) ↔ (((i : ℕ) + 1) % m = (j : ℕ) ∨ ((j : ℕ) + 1) % m = (i : ℕ))));
let good := fun d : Graph × ℕ => OK (d.1.1 + 1) (pack d).1 d.2;
∃ (g : Graph × ℕ → Graph × ℕ) (b : ℕ → ℕ) (c : ℕ),
  PEqualNP.CircuitLowerBounds.ComputableWithin code code g (fun d => c * ((code d).length + 1)^c) ∧
  (∀ d, good d ↔ good (g d)) ∧ (∀ d, (g d).2 ≤ d.2) ∧ ∀ d, (g d).1.1 ≤ b d.2 := by
  intro enc Graph pack code OK good
  obtain ⟨f, h, hf, identify⟩ := find
  obtain ⟨g, b, hg, no, yes⟩ := reduce
  obtain ⟨alg⟩ := OG.S5b5e2b55904473707082bfc9f00014bd code middleCode code f g hf hg
  obtain ⟨c,hc⟩ := poly_bound alg.time
  let B (k : ℕ) := 3 + (Finset.range (h k + 1)).sup (b k)
  have cert (d : Input) : (GraphKernel.good d ↔ GraphKernel.good (g (f d))) ∧ (g (f d)).2 ≤ d.2 ∧
      (g (f d)).1.1 ≤ B d.2 := by
    rcases identify d with ⟨h0,bad⟩ | ⟨S,hs,chl,small⟩
    · rw [h0,no]
      exact ⟨⟨fun h => (bad h).elim, fun h => (square_no h).elim⟩, Nat.zero_le _, Nat.le_add_right 3 _⟩
    · rw [hs]
      obtain ⟨eq,bud,sz⟩ := yes d S chl
      have ht : b d.2 S.card ≤ (Finset.range (h d.2+1)).sup (b d.2) :=
        Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le small))
      exact ⟨eq, bud, sz.trans (ht.trans (Nat.le_add_left _ _))⟩
  refine ⟨g ∘ f,B,c,?_,fun d => (cert d).1,fun d => (cert d).2.1,fun d => (cert d).2.2⟩
  refine ⟨alg.toTM2ComputableAux, fun d => ?_⟩
  have tm := alg.outputsFun d
  exact ⟨⟨tm.toEvalsTo, tm.steps_le_m.trans (hc _)⟩⟩
