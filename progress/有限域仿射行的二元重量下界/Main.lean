import Mathlib

-- Formalized with Codex assistance.
theorem OG.S888fe406ea2208a1b988d6eee106d8b6 :
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (L : F → Bool), L 0 = false → L 1 = true → (∀ x y, L (x+y) = if L y then !(L x) else L x) → ∀ (m : ℕ) (a b : Fin m → F), Fintype.card F * (Finset.univ.filter (fun i => a i ≠ 0)).card ≤ 2*(Finset.univ.filter (fun p : Fin m × F => L (a p.1*p.2+b p.1) = true)).card := by
  intro F _ _ _ L _ h1 add m a b
  let I := Finset.univ.filter fun i => a i ≠ 0
  let A := Finset.univ.filter fun p : Fin m × F => L (a p.1*p.2+b p.1) = true
  have toggle (i : I) (x : F) :
      L (a i * (x + (a i)⁻¹) + b i) = !L (a i * x + b i) := by
    have ha : a i ≠ 0 := (Finset.mem_filter.mp i.property).2
    rw [mul_add, mul_inv_cancel₀ ha, add_right_comm, add, h1]
    rfl
  have hit (p : ↥I × F) :
      (p.1.val, if L (a p.1 * p.2 + b p.1) then p.2 else p.2 + (a p.1)⁻¹) ∈ A := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only
    cases hx : L (a p.1 * p.2 + b p.1) <;> simp [toggle, hx]
  let enc (p : ↥I × F) : Bool × ↥A := (L (a p.1 * p.2 + b p.1), ⟨_, hit p⟩)
  have inj : Function.Injective enc := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    have z := congrArg (fun p : Bool × ↥A => p.2.val) eq
    have e : i = j := Subtype.ext (congrArg Prod.fst z)
    subst j
    have t : L (a i*x + b i) = L (a i*y + b i) := congrArg Prod.fst eq
    have e2 := congrArg Prod.snd z
    change (if L (a i*x + b i) then x else x + (a i)⁻¹) = (if L (a i*y + b i) then y else y + (a i)⁻¹) at e2
    rw [t] at e2
    split at e2
    · exact Prod.ext rfl e2
    · exact Prod.ext rfl (add_right_cancel e2)
  have hc := Fintype.card_le_of_injective enc inj
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Fintype.card_bool, mul_comm I.card] at hc
  exact hc
