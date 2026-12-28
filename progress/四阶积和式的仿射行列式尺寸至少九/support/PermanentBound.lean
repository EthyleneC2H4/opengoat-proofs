import Mathlib

-- Formalized with Codex assistance.
namespace FullH
abbrev Pos := Fin 4 × Fin 4
def H : Matrix Pos Pos ℚ := fun p q =>
  if p.1 = q.1 ∨ p.2 = q.2 then 0 else
  if p.1 = 0 ∨ p.2 = 0 ∨ q.1 = 0 ∨ q.2 = 0 then 2 else -2

def nums : List (List ℤ) := [
  [12, -2, -2, -2, -2, 1, 1, 1, -2, 1, 1, 1, -2, 1, 1, 1],
  [-2, -4, 2, 2, 1, -2, 1, 1, 1, -2, 1, 1, 1, -2, 1, 1],
  [-2, 2, -4, 2, 1, 1, -2, 1, 1, 1, -2, 1, 1, 1, -2, 1],
  [-2, 2, 2, -4, 1, 1, 1, -2, 1, 1, 1, -2, 1, 1, 1, -2],
  [-2, 1, 1, 1, -4, -2, -2, -2, 2, 1, 1, 1, 2, 1, 1, 1],
  [1, -2, 1, 1, -2, -4, 2, 2, 1, 2, -1, -1, 1, 2, -1, -1],
  [1, 1, -2, 1, -2, 2, -4, 2, 1, -1, 2, -1, 1, -1, 2, -1],
  [1, 1, 1, -2, -2, 2, 2, -4, 1, -1, -1, 2, 1, -1, -1, 2],
  [-2, 1, 1, 1, 2, 1, 1, 1, -4, -2, -2, -2, 2, 1, 1, 1],
  [1, -2, 1, 1, 1, 2, -1, -1, -2, -4, 2, 2, 1, 2, -1, -1],
  [1, 1, -2, 1, 1, -1, 2, -1, -2, 2, -4, 2, 1, -1, 2, -1],
  [1, 1, 1, -2, 1, -1, -1, 2, -2, 2, 2, -4, 1, -1, -1, 2],
  [-2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, -4, -2, -2, -2],
  [1, -2, 1, 1, 1, 2, -1, -1, 1, 2, -1, -1, -2, -4, 2, 2],
  [1, 1, -2, 1, 1, -1, 2, -1, 1, -1, 2, -1, -2, 2, -4, 2],
  [1, 1, 1, -2, 1, -1, -1, 2, 1, -1, -1, 2, -2, 2, 2, -4]]

def K : Matrix Pos Pos ℚ := fun p q =>
  (((nums.getD (4*p.1.val + p.2.val) []).getD (4*q.1.val + q.2.val) 0 : ℤ) : ℚ) / 18

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 12000 in
lemma inv : H * K = 1 := by
  have eq : ∀ a b c d : Fin 4, (H * K) (a,b) (c,d) = (1 : Matrix Pos Pos ℚ) (a,b) (c,d) := by
    decide +kernel
  exact Matrix.ext fun p q => eq p.1 p.2 q.1 q.2
end FullH

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 14000 in
theorem OG.S593c842fe57adb97570ded45e4f67943 :
    let M0 : Matrix (Fin 4) (Fin 4) ℚ := fun i j => if i = 0 ∧ j = 0 then -3 else 1; let H : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℚ := fun p q => if p.1 = q.1 ∨ p.2 = q.2 then 0 else ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => σ p.1 = p.2 ∧ σ q.1 = q.2), ∏ r ∈ (Finset.univ.erase p.1).erase q.1, M0 r (σ r); H.det ≠ 0 := by
  intro M H
  have eq : ∀ a b c d : Fin 4, H (a,b) (c,d) = FullH.H (a,b) (c,d) := by
    unfold H M
    decide +kernel
  have h : H = FullH.H := Matrix.ext fun p q => eq p.1 p.2 q.1 q.2
  rw [h]
  exact Matrix.det_ne_zero_of_right_inverse FullH.inv
namespace PermFour
open Finset Matrix Module
abbrev I := Fin 4
abbrev S := Equiv.Perm I
abbrev P := I × I
abbrev V := P → ℂ
noncomputable section

def perm (M : V) : ℂ := ∑ σ : S, ∏ i, M (i,σ i)
def diff (M y : V) : ℂ := ∑ σ : S, ∑ i : I,
  (∏ r ∈ (univ.erase i), M (r,σ r)) * y (i,σ i)
def dd (M x y : V) : ℂ := ∑ σ : S, ∑ i : I,
  (∑ j ∈ (univ.erase i), (∏ r ∈ ((univ.erase i).erase j), M (r,σ r)) * x (j,σ j)) * y (i,σ i)

lemma directional (s : Finset I) (σ : S) (M y : V) :
    HasDerivAt (fun t : ℂ => ∏ r ∈ s, (M + t • y) (r,σ r))
      (∑ i ∈ s, (∏ r ∈ s.erase i, M (r,σ r)) * y (i,σ i)) 0 := by
  let g := fun (r : I) (t : ℂ) => (M + t • y) (r,σ r)
  have h (r : I) : HasDerivAt (g r) (y (r,σ r)) 0 := by
    simpa [g,smul_eq_mul] using
      (((hasDerivAt_id' (0 : ℂ)).mul_const (y (r,σ r))).const_add (M (r,σ r)))
  simpa [g,smul_eq_mul] using
    (HasDerivAt.fun_finsetProd (u := s) (f := g) (f' := fun i => y (i,σ i)) (fun i _ => h i))

lemma first (M y : V) (h : ∀ t : ℂ, perm (M + t • y) = 0) : diff M y = 0 := by
  have g : HasDerivAt (fun t : ℂ => perm (M + t • y)) (diff M y) 0 := by
    unfold perm diff
    exact HasDerivAt.fun_sum (fun σ _ => directional univ σ M y)
  rw [show (fun t : ℂ => perm (M + t • y)) = fun _ => 0 from funext h] at g
  exact g.unique (hasDerivAt_const _ _)

lemma mixed (M x y : V) (h : ∀ s t : ℂ, perm (M + s • x + t • y) = 0) : dd M x y = 0 := by
  have h1 (s : ℂ) := first (M + s • x) y (h s)
  have g : HasDerivAt (fun t : ℂ => diff (M + t • x) y) (dd M x y) 0 := by
    unfold diff dd
    exact HasDerivAt.fun_sum (fun σ _ => HasDerivAt.fun_sum (fun i _ =>
      (directional (univ.erase i) σ M x).mul_const (y (i,σ i))))
  rw [show (fun t : ℂ => diff (M + t • x) y) = fun _ => 0 from funext h1] at g
  exact g.unique (hasDerivAt_const _ _)

lemma half {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (W : Submodule ℂ U) (b : U →ₗ[ℂ] Module.Dual ℂ U) (hinj : Function.Injective b)
    (h : ∀ x ∈ W, ∀ y ∈ W, b x y = 0) :
    2 * finrank ℂ W ≤ finrank ℂ U := by
  let f : W →ₗ[ℂ] W.dualAnnihilator := (b.comp W.subtype).codRestrict W.dualAnnihilator
    (fun x => (Submodule.mem_dualAnnihilator _).mpr (h x x.property))
  have hf : Function.Injective f := fun _ _ e => Subtype.ext (hinj (congrArg Subtype.val e))
  have l := LinearMap.finrank_le_finrank_of_injective hf
  have a := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  omega


-- Write each entry as a sum over the permutations that use both cells.
def cof (M : V) (σ : S) (i j : I) :=
  if j = i then 0 else ∏ r ∈ (univ.erase i).erase j, M (r,σ r)

def hess (M : V) : Matrix P P ℂ := fun p q =>
  ∑ σ : S, if σ p.1 = p.2 then
    (if σ q.1 = q.2 then cof M σ p.1 q.1 else 0) else 0

def form (M : V) : V →ₗ[ℂ] Module.Dual ℂ V :=
  (dotProductBilin ℂ ℂ).comp (hess M).mulVecLin

lemma action (M x y : V) : form M x y = dd M x y := by
  change ((hess M) *ᵥ x) ⬝ᵥ y = _
  have row (i : I) (c : I) :
      ((hess M) *ᵥ x) (i,c) =
        ∑ σ : S, if σ i = c then
          ∑ j ∈ univ.erase i, (∏ r ∈ (univ.erase i).erase j, M (r,σ r)) * x (j,σ j)
          else 0 := by
    simp only [mulVec, dotProduct, hess, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    by_cases hi : σ i = c
    · simp only [hi,ite_true,Fintype.sum_prod_type,ite_mul,zero_mul,Finset.sum_ite_eq,
        mem_univ]
      trans ∑ j ∈ univ.erase i, cof M σ i j * x (j,σ j)
      · symm
        apply Finset.sum_subset (erase_subset i univ)
        intro j hj hne
        simp at hne
        simp [cof,hne]
      · apply sum_congr rfl
        intro j hj
        simp [cof,(mem_erase.mp hj).1]
    · simp [hi]
  unfold dotProduct dd
  rw [Fintype.sum_prod_type,Finset.sum_comm (s := (univ : Finset S))]
  refine sum_congr rfl (fun i _ => ?_)
  simp_rw [row,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul,sub_mul,Finset.sum_mul,Finset.sum_sub_distrib]

def baseQ (i j : I) : ℚ := if i = 0 ∧ j = 0 then -3 else 1
def base (p : P) : ℂ := ↑(baseQ p.1 p.2)
def hQ : Matrix P P ℚ := fun p q =>
  if p.1 = q.1 ∨ p.2 = q.2 then 0 else
    ∑ σ ∈ univ.filter (fun σ : S => σ p.1 = p.2 ∧ σ q.1 = q.2),
      ∏ r ∈ (univ.erase p.1).erase q.1, baseQ r (σ r)

lemma base_zero : perm base = 0 := by
  have e : (∑ σ : S, ∏ i, baseQ i (σ i)) = 0 := by decide +kernel
  simpa [perm,base] using congrArg (Rat.castHom ℂ) e

lemma transfer : hess base = (Rat.castHom ℂ).mapMatrix hQ := by
  ext p q
  simp only [hess,RingHom.mapMatrix_apply,Matrix.map_apply,hQ]
  split_ifs with e
  · rw [map_zero]
    apply sum_eq_zero
    intro σ _
    by_cases a : σ p.1 = p.2
    · by_cases b : σ q.1 = q.2
      · have eq : q.1 = p.1 := by
          rcases e with e|e
          · exact e.symm
          · exact σ.injective (b.trans (e.symm.trans a.symm))
        simp [a,cof,eq]
      · simp [b]
    · simp [a]
  · rw [map_sum, sum_filter]
    apply sum_congr rfl
    intro σ _
    have neq : q.1 ≠ p.1 := Ne.symm (not_or.mp e).1
    by_cases a : σ p.1 = p.2 <;> by_cases b : σ q.1 = q.2 <;>
      simp [a,b,cof,neq,base,map_prod]

lemma injective : Function.Injective (form base) := by
  have d : hQ.det ≠ 0 := OG.S593c842fe57adb97570ded45e4f67943
  have d' : (hess base).det ≠ 0 := by
    rw [transfer,← RingHom.map_det]
    exact (map_ne_zero_iff (Rat.castHom ℂ) (Rat.castHom ℂ).injective).mpr d
  intro x y e
  apply Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_iff_isUnit_det _ |>.mpr (isUnit_iff_ne_zero.mpr d'))
  funext i
  have m : ((hess base) *ᵥ x) ⬝ᵥ Pi.single i 1 =
      ((hess base) *ᵥ y) ⬝ᵥ Pi.single i 1 := DFunLike.congr_fun e (Pi.single i 1)
  simpa [dotProduct_single] using m

-- A kernel vector of the singular pencil at base cuts out an affine
-- subspace of zeros. Its direction space is totally isotropic for the Hessian.
theorem lower_bound (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (B : Fin 4 → Fin 4 → Matrix (Fin n) (Fin n) ℂ)
    (hp : ∀ X : Matrix (Fin 4) (Fin 4) ℂ, (∑ σ : Equiv.Perm (Fin 4), ∏ i, X i (σ i)) =
      (A + ∑ i, ∑ j, X i j • B i j).det) : 8 ≤ n := by
  let D : V →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun x => ∑ i, ∑ j, x (i,j) • B i j
      map_add' := by
        intro x y
        simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
      map_smul' := by
        intro t x
        simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply] }
  have repr (x : V) : perm x = (A + D x).det := hp (fun i j => x (i,j))
  have zero : (A + D base).det = 0 := (repr base).symm.trans base_zero
  obtain ⟨v,hv,ev⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr zero
  let F : V →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun x => D x *ᵥ v
      map_add' := by intro x y; rw [map_add,Matrix.add_mulVec]
      map_smul' := by intro t x; rw [map_smul,Matrix.smul_mulVec]; rfl }
  have flat (z : V) (hz : z ∈ F.ker) : perm (base + z) = 0 := by
    rw [repr, map_add, ← add_assoc]
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨v,hv,?_⟩
    rw [Matrix.add_mulVec,ev,zero_add]
    exact hz
  have iso (x : V) (hx : x ∈ F.ker) (y : V) (hy : y ∈ F.ker) : form base x y = 0 := by
    rw [action]
    apply mixed
    intro s t
    rw [add_assoc]
    exact flat _ (F.ker.add_mem (F.ker.smul_mem s hx) (F.ker.smul_mem t hy))
  have w := half F.ker (form base) injective iso
  have r := F.finrank_range_add_finrank_ker
  have b := F.range.finrank_le
  have dim : finrank ℂ V = 16 := by simp [V,P,I]
  rw [dim] at w r
  rw [Module.finrank_pi,Fintype.card_fin] at b
  omega

end
end PermFour
