import Mathlib
import PEqualNP.Defs.Encodings

open PEqualNP.Library.Encodings in

-- Formalized with Codex assistance.
theorem OG.S53998a69e619504feb666b5e81c3d0b4 :
    open PEqualNP.Library.Encodings in
    ∀ (f : List Bool → List Bool), let C := fun x => frame x ++ frame (f x); ∀ (L : List (List Bool)) (x : List Bool), let R := L.filter (fun y => decide (f y ≠ f x)); ∀ z : List Bool, z ∈ (x :: R).map f ↔ z ∈ (x :: L).map f := by
  intro f C L x R z
  simp only [R, List.map_cons, List.mem_cons, List.mem_map, List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro (h|⟨y,⟨hy,_⟩,h⟩)
    · exact .inl h
    · exact .inr ⟨y,hy,h⟩
  · rintro (h|⟨y,hy,h⟩)
    · exact .inl h
    · by_cases eq : z = f x
      · exact .inl eq
      · exact .inr ⟨y,⟨hy,by simpa [h] using eq⟩,h⟩
