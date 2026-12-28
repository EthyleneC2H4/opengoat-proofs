import Mathlib

-- Formalized with Codex assistance.
theorem OG.Sf8982c7c059ea252965e992972389c2a :
    ∀ (I : Type) [Fintype I] [DecidableEq I] (D : Finset (Finset I)) (n : ℕ),
      2^Fintype.card I * (2^Fintype.card I - D.card)^n < (2^Fintype.card I)^n →
      ∃ menu : Fin n → Finset I, ∀ x : Finset I, ∃ j, symmDiff x (menu j) ∈ D := by
  intro I _ _ D n small
  classical
  by_contra! h
  choose miss outside using h
  let encode (menu : Fin n → Finset I) : Finset I × (Fin n → ↥(Dᶜ)) :=
    (miss menu, fun j => ⟨symmDiff (miss menu) (menu j), Finset.mem_compl.mpr (outside menu j)⟩)
  have inj : Function.Injective encode := by
    intro a b hab
    have key : miss a = miss b := congrArg Prod.fst hab
    funext j
    have same : symmDiff (miss a) (a j) = symmDiff (miss b) (b j) :=
      congrArg (fun z : Finset I × (Fin n → ↥(Dᶜ)) => (z.2 j).val) hab
    rw [key] at same
    simpa only [symmDiff_symmDiff_cancel_left] using congrArg (symmDiff (miss b)) same
  have le := Fintype.card_le_of_injective encode inj
  apply (not_le.mpr small)
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_finset,
    Fintype.card_coe, Finset.card_compl] using le

