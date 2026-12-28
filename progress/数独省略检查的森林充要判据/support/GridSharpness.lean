import Mathlib

-- Local companion to 90a68c8441bf. Each of the four hypotheses about
-- skipped checks is individually needed for a uniform statement.
namespace R12.Grid
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096
abbrev I := Fin 2
abbrev Fine := I × I
abbrev Board := I → I → I → I → Fin 4

def distinct (f : Fine → Fin 4) := ∀ x y : Fine, f x = f y → x = y
def badRows (g : Board) (i a : I) := ¬ distinct fun p => g i a p.1 p.2
def badCols (g : Board) (j b : I) := ¬ distinct fun p => g p.1 p.2 j b
def badBoxes (g : Board) (j i : I) := ¬ distinct fun p => g i p.1 j p.2
def uniqueInGroup (H : I → I → Prop) := ∀ i a b, H i a → H i b → a = b
def rule (g : Board) (r : Fin 4) : Prop :=
  if r = 0 then uniqueInGroup (badRows g)
  else if r = 1 then uniqueInGroup (badCols g)
  else if r = 2 then uniqueInGroup (badBoxes g)
  else ∀ j b i, badCols g j b → ¬ badBoxes g j i

-- Start from a valid 4 by 4 board. Perturb two rows, two columns,
-- two boxes or one cell, respectively. Only the first column changes
-- except for the within-row exchange in the second example.
def exampleBoard (r : Fin 4) : Board := fun i a j b =>
  let x := 2*i.val + a.val
  let y := 2*j.val + b.val
  let raw : List (List (Fin 4)) :=
    if r = 0 then [[2,1,2,3], [0,3,0,1], [1,0,3,2], [3,2,1,0]]
    else if r = 1 then [[1,0,2,3], [2,3,0,1], [1,0,3,2], [3,2,1,0]]
    else if r = 2 then [[1,1,2,3], [2,3,0,1], [0,0,3,2], [3,2,1,0]]
    else [[1,1,2,3], [2,3,0,1], [1,0,3,2], [3,2,1,0]]
  (raw.getD x []).getD y 0

theorem examples : ∀ r : Fin 4,
    (∀ s : Fin 4, rule (exampleBoard r) s ↔ r ≠ s) ∧
    ((∃ i a, badRows (exampleBoard r) i a) ∨
     (∃ j b, badCols (exampleBoard r) j b) ∨
      ∃ j i, badBoxes (exampleBoard r) j i) := by
  have all : ∀ r : Fin 4,
      (uniqueInGroup (badRows (exampleBoard r)) ↔ r ≠ 0) ∧
      (uniqueInGroup (badCols (exampleBoard r)) ↔ r ≠ 1) ∧
      (uniqueInGroup (badBoxes (exampleBoard r)) ↔ r ≠ 2) ∧
      ((∀ j b i, badCols (exampleBoard r) j b → ¬ badBoxes (exampleBoard r) j i) ↔ r ≠ 3) := by
    unfold uniqueInGroup badRows badCols badBoxes distinct
    decide +kernel
  have fails : ∀ r : Fin 4, (∃ i a, badRows (exampleBoard r) i a) ∨
      (∃ j b, badCols (exampleBoard r) j b) ∨ (∃ j i, badBoxes (exampleBoard r) j i) := by
    unfold badRows badCols badBoxes distinct
    decide +kernel
  intro r
  refine ⟨?_,fails r⟩
  intro s
  fin_cases s
  · exact (all r).1
  · exact (all r).2.1
  · exact (all r).2.2.1
  · exact (all r).2.2.2

-- Omitting precisely the failed groups leaves all the required
-- checks true, yet the board is invalid.
theorem sharp : ∀ r : Fin 4, ∃ (g : Board) (R C D : I → I → Prop),
    ((∀ i a, ¬ R i a → Function.Injective (fun p : Fine => g i a p.1 p.2)) ∧
     (∀ j b, ¬ C j b → Function.Injective (fun p : Fine => g p.1 p.2 j b)) ∧
     (∀ j i, ¬ D j i → Function.Injective (fun p : Fine => g i p.1 j p.2))) ∧
    ((uniqueInGroup R ↔ r ≠ 0) ∧ (uniqueInGroup C ↔ r ≠ 1) ∧
      (uniqueInGroup D ↔ r ≠ 2) ∧
      ((∀ j b i, C j b → ¬ D j i) ↔ r ≠ 3)) ∧
    ((∃ i a, badRows g i a) ∨ (∃ j b, badCols g j b) ∨ ∃ j i, badBoxes g j i) := by
  intro r
  let g := exampleBoard r
  obtain ⟨h,fail⟩ := examples r
  refine ⟨g,badRows g,badCols g,badBoxes g,?_,⟨h 0,h 1,h 2,h 3⟩,fail⟩
  constructor
  · exact fun i a ok x y he => (not_not.mp ok) x y he
  constructor
  · exact fun j b ok x y he => (not_not.mp ok) x y he
  · exact fun j i ok x y he => (not_not.mp ok) x y he
end R12.Grid
