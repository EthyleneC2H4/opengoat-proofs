import Mathlib
import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.MetaComplexity

namespace PEqualNP.Library
end PEqualNP.Library

-- Formalized with Codex assistance.
theorem OG.S50aa765d42286de9d1bc99aaac2d6731 :
    open PEqualNP.Library in
    ∀ (n : ℕ) (f g : (Fin n → Bool) → Bool) (H : Finset (Fin n → Bool)) (s t : ℕ), (t + 2) * (H.filter (fun x => f x ≠ g x)).card ≤ H.card → (∀ C, PEqualNP.MetaComplexity.HasCircuitSize n C s → 2 * t * (H.filter (fun x => C x = f x)).card ≤ (t + 1) * H.card) → ∃ K : Finset (Fin n → Bool), K.card + (H.filter (fun x => f x ≠ g x)).card = H.card ∧ (∀ x ∈ K, f x = g x) ∧ ∀ C, PEqualNP.MetaComplexity.HasCircuitSize n C s → 2 * t * (K.filter (fun x => C x = g x)).card ≤ (t + 2) * K.card := by
  intro n f g H s t hdist hard
  let K := H.filter (fun x => f x = g x)
  let B := H.filter (fun x => f x ≠ g x)
  have sizes : K.card + B.card = H.card :=
    Finset.card_filter_add_card_filter_not (fun x => f x = g x)
  refine ⟨K, sizes, fun x hx => (Finset.mem_filter.mp hx).2, ?_⟩
  intro C hc
  have incl : K.filter (fun x => C x = g x) ⊆ H.filter (fun x => C x = f x) := by
    intro x hx
    obtain ⟨hxK, hxg⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxH, hfg⟩ := Finset.mem_filter.mp hxK
    exact Finset.mem_filter.mpr ⟨hxH, hxg.trans hfg.symm⟩
  calc
    _ ≤ 2 * t * (H.filter (fun x => C x = f x)).card :=
      Nat.mul_le_mul_left _ (Finset.card_le_card incl)
    _ ≤ (t + 1) * H.card := hard C hc
    _ ≤ (t + 2) * K.card := by
      change (t + 2) * B.card ≤ H.card at hdist
      have balance := congrArg (fun m : ℕ => (t + 2) * m) sizes
      rw [Nat.mul_add] at balance
      nlinarith
