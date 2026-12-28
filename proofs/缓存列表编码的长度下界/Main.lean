import Mathlib
import PEqualNP.Defs.Encodings

open PEqualNP.Library.Encodings in

-- Formalized with Codex assistance.
theorem OG.S49d56145b51ace250d94c65387682842 :
    open PEqualNP.Library.Encodings in
    ∀ (f : List Bool → List Bool), let C := fun x => frame x ++ frame (f x); ∀ L : List (List Bool), 8*L.length + 2 ≤ (encList C L).length := by
  intro f C L
  have fl (v : List Bool) : (frame v).length = 2*v.length + 2 := by
    unfold frame
    rw [List.length_append]
    induction v <;> simp_all <;> omega
  have flat (xs : List (List Bool)) : (xs.map C).flatten = xs.flatMap C := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp [ih]
  rw [encList,fl,flat]
  have aux : 4*L.length ≤ (L.flatMap C).length := by
    induction L with
    | nil => simp
    | cons x r ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      have hc : (C x).length = (2*x.length+2)+(2*(f x).length+2) := by
        unfold C
        rw [List.length_append,fl,fl]
      omega
  omega
