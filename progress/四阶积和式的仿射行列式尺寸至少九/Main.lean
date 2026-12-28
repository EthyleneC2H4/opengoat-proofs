import Mathlib

-- Formalized with Codex assistance.
-- Reuses our Hessian certificate from OpenGoat da5c3aab8beb (same proof, local lemma name).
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
theorem FullH.det_nonzero :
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
  have d : hQ.det ≠ 0 := FullH.det_nonzero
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

namespace SmoothDet
open Finset Matrix Module
noncomputable section
variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ

-- A nonzero first variation forces some single-column replacement to be invertible.
lemma vary (A B : M) : HasDerivAt (fun t : ℂ => (A + t • B).det)
    (∑ j, (A.updateCol j (B.col j)).det) 0 := by
  let f := fun (σ : Equiv.Perm (Fin n)) (i : Fin n) (t : ℂ) => A (σ i) i + t * B (σ i) i
  have h (σ : Equiv.Perm (Fin n)) (i : Fin n) :
      HasDerivAt (f σ i) (B (σ i) i) 0 := by
    simpa [f] using (((hasDerivAt_id' (0:ℂ)).mul_const (B (σ i) i)).const_add (A (σ i) i))
  have g (σ : Equiv.Perm (Fin n)) :
      HasDerivAt (fun t : ℂ => (↑(Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, f σ i t)
      (∑ j, (↑(Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, (A.updateCol j (B.col j)) (σ i) i) 0 := by
    have rwprod (j : Fin n) : (∏ i, (A.updateCol j (B.col j)) (σ i) i) =
        (∏ i ∈ univ.erase j, A (σ i) i) * B (σ j) j := by
      rw [← Finset.prod_erase_mul _ _ (mem_univ j)]
      congr 1
      · apply prod_congr rfl
        intro i hi
        simp [(mem_erase.mp hi).1]
      · simp
    simp_rw [rwprod]
    rw [← Finset.mul_sum]
    apply HasDerivAt.const_mul
    simpa [f,smul_eq_mul] using (HasDerivAt.fun_finsetProd (u := univ)
      (f := f σ) (f' := fun i => B (σ i) i) (fun i _ => h σ i))
  simp_rw [Matrix.det_apply']
  rw [sum_comm (s := univ) (t := (univ : Finset (Equiv.Perm (Fin n))))]
  exact HasDerivAt.fun_sum (fun σ _ => g σ)

end
end SmoothDet

-- Local strengthening. At the equality dimension every kernel vector must
-- also be killed by the constant part of the affine pencil.
namespace PermFour
open Finset Matrix Module Filter Topology
noncomputable section
abbrev U := Fin 8 → ℂ
abbrev Mat := Matrix (Fin 8) (Fin 8) ℂ

lemma homogeneous (t : ℂ) (X : V) : perm (t • X) = t^4 * perm X := by
  simp [perm,smul_eq_mul,Finset.prod_mul_distrib,Finset.mul_sum,I]

lemma cont_perm : Continuous perm := by
  unfold perm
  fun_prop

lemma cont_hessian : Continuous (fun M => (hess M).det) := by
  apply Continuous.matrix_det
  apply continuous_matrix
  intro p q
  unfold hess
  refine continuous_finsetSum _ (fun σ _ => ?_)
  by_cases a : σ p.1 = p.2
  · by_cases b : σ q.1 = q.2
    · simp only [a,b,ite_true,cof]
      split_ifs <;> fun_prop
    · simp [b]; exact continuous_const
  · simp [a]; exact continuous_const

lemma nd_of_det {M : V} (h : (hess M).det ≠ 0) : Function.Injective (form M) := by
  intro x y e
  apply Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_iff_isUnit_det _ |>.mpr (isUnit_iff_ne_zero.mpr h))
  funext i
  have m : ((hess M) *ᵥ x) ⬝ᵥ Pi.single i 1 =
      ((hess M) *ᵥ y) ⬝ᵥ Pi.single i 1 := DFunLike.congr_fun e (Pi.single i 1)
  simpa [dotProduct_single] using m

def atVec (D : V →ₗ[ℂ] Mat) (v : U) : V →ₗ[ℂ] U where
  toFun x := D x *ᵥ v
  map_add' := by intro x y; rw [map_add,Matrix.add_mulVec]
  map_smul' := by intro t x; rw [map_smul,Matrix.smul_mulVec]; rfl

lemma cone (M z : V) (h : ∀ a : ℂ, perm (M + a • z) = 0) (t : ℂ) :
    perm (z + t • M) = 0 := by
  have e (a : ℂ) (ha : a ≠ 0) : perm (z + a • M) = 0 := by
    rw [show z + a • M = a • (M + a⁻¹ • z) by rw [smul_add,smul_inv_smul₀ ha,add_comm],
      homogeneous, h, mul_zero]
  by_cases ht : t = 0
  · subst t
    have c : Continuous (fun a : ℂ => perm (z + a • M)) := cont_perm.comp (by fun_prop)
    have l := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
    exact tendsto_nhds_unique l (tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with a ha
      exact (e a ha).symm))
  exact e t ht

lemma kernel_constraint (A : Mat) (D : V →ₗ[ℂ] Mat)
    (rep : ∀ X, perm X = (A + D X).det)
    (M : V) (hd : (hess M).det ≠ 0)
    (v : U) (hv : v ≠ 0) (ev : (A + D M) *ᵥ v = 0) :
    A *ᵥ v = 0 ∧ Function.Surjective (atVec D v) := by
  let F := atVec D v
  let W := F.ker ⊔ ℂ ∙ M
  have le : F.ker ≤ W := le_sup_left
  have hm : M ∈ W := (show ℂ ∙ M ≤ W from le_sup_right) (Submodule.mem_span_singleton_self M)
  have flat (Z : V) (hz : Z ∈ W) : perm Z = 0 := by
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hy
    apply cone M x _ t
    intro a
    rw [rep,map_add,map_smul,← add_assoc]
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨v,hv,?_⟩
    change D x *ᵥ v = 0 at hx
    rw [Matrix.add_mulVec,ev,Matrix.smul_mulVec,hx,smul_zero,add_zero]
  have iso (x : V) (hx : x ∈ W) (y : V) (hy : y ∈ W) : form M x y = 0 := by
    rw [action]
    apply mixed
    intro s t
    exact flat _ (W.add_mem (W.add_mem hm (W.smul_mem s hx)) (W.smul_mem t hy))
  have d := half W (form M) (nd_of_det hd) iso
  have r := F.finrank_range_add_finrank_ker
  have b := F.range.finrank_le
  have c := Submodule.finrank_mono le
  have dv : finrank ℂ V = 16 := by simp [V,P,I]
  have du : finrank ℂ U = 8 := by simp [U]
  rw [dv] at d r
  rw [du] at b
  have eq := Submodule.eq_of_le_of_finrank_eq le (by omega)
  have he : D M *ᵥ v = 0 := (show M ∈ F.ker from eq.symm ▸ hm)
  rw [Matrix.add_mulVec,he,add_zero] at ev
  exact ⟨ev,LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (show finrank ℂ F.range = finrank ℂ U by omega))⟩
-- Moving in cell (0,0) gives an affine coordinate transverse to the zero set.
def unitCell (p : P) : ℂ := if p = (0,0) then 1 else 0
lemma pencil (Y : V) (t : ℂ) :
    perm (Y + t • unitCell) = perm Y + t * (perm (Y + unitCell) - perm Y) := by
  unfold perm
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro σ _
  by_cases h : σ 0 = 0 <;> simp [Fin.prod_univ_four,unitCell,h,smul_eq_mul]; ring

lemma step_one : perm (base + unitCell) = 6 := by
  have r : (∑ σ : S, ∏ i, (baseQ i (σ i) + if (i,σ i) = (0,0) then 1 else 0)) = 6 := by
    decide +kernel
  simpa [perm,base,unitCell,apply_ite ((↑) : ℚ → ℂ)] using congrArg (Rat.castHom ℂ) r

lemma line (s : ℂ) : perm (base + s • unitCell) = 6*s := by
  rw [pencil,base_zero,step_one]
  ring

lemma base_nd : (hess base).det ≠ 0 := by
  have d : hQ.det ≠ 0 := FullH.det_nonzero
  rw [transfer,← RingHom.map_det]
  exact (map_ne_zero_iff (Rat.castHom ℂ) (Rat.castHom ℂ).injective).mpr d

lemma corrected (X : V) :
    ∃ g : ℂ → ℂ, g 0 = 0 ∧ DifferentiableAt ℂ g 0 ∧
      ∀ᶠ t in 𝓝 (0:ℂ), perm (base + t • X + g t • unitCell) = 0 := by
  let Y := fun t : ℂ => base + t • X
  let a := fun t => perm (Y t)
  let b := fun t => perm (Y t + unitCell) - a t
  have a0 : a 0 = 0 := by simp [a,Y,base_zero]
  have b0 : b 0 ≠ 0 := by simp [b,a0,Y,step_one]
  have da : DifferentiableAt ℂ a 0 := by unfold a Y perm; fun_prop
  have db : DifferentiableAt ℂ b 0 := by
    apply DifferentiableAt.sub _ da
    unfold Y perm
    fun_prop
  refine ⟨fun t => -(a t / b t), by simp [a0], (da.div db b0).neg, ?_⟩
  filter_upwards [db.continuousAt.eventually_ne b0] with t ht
  rw [pencil]
  change a t + -(a t / b t) * b t = 0
  rw [neg_mul, div_mul_cancel₀ _ ht,add_neg_cancel]

lemma get_vector (A : Mat) (D : V →ₗ[ℂ] Mat) (rep : ∀ X, perm X = (A + D X).det) :
    ∃ b : U, (A + D base).adjugate *ᵥ b ≠ 0 := by
  have h (t : ℂ) : (A + D base + t • D unitCell).det = 6*t := by
    rw [add_assoc,← map_smul,← map_add,← rep,line]
  have dp := SmoothDet.vary (A + D base) (D unitCell)
  rw [show (fun t : ℂ => (A + D base + t • D unitCell).det) = fun t => 6*t from funext h] at dp
  have de := dp.unique ((hasDerivAt_id' (0:ℂ)).const_mul 6)
  by_contra! h0
  have van (j : Fin 8) : ((A + D base).updateCol j ((D unitCell).col j)).det = 0 := by
    rw [← Matrix.cramer_apply,Matrix.cramer_eq_adjugate_mulVec,h0]
    rfl
  simp [van] at de

lemma adj_zero (A : Mat) (D : V →ₗ[ℂ] Mat) (rep : ∀ X, perm X = (A + D X).det)
    (b : U) {M : V} (hp : perm M = 0) :
    (A + D M) *ᵥ ((A + D M).adjugate *ᵥ b) = 0 := by
  rw [Matrix.mulVec_mulVec,Matrix.mul_adjugate,← rep,hp,zero_smul,Matrix.zero_mulVec]

-- Differentiate along the zero set. Only continuity of the adjugate vector
-- is needed: the difference quotients lie in a fixed closed linear image.
lemma tangent (A : Mat) (D : V →ₗ[ℂ] Mat) (rep : ∀ X, perm X = (A + D X).det)
    (b : U) (X : V) :
    ∃ c : ℂ, ∃ u : U, A *ᵥ u = 0 ∧
      D X *ᵥ ((A + D base).adjugate *ᵥ b) +
        c • D unitCell *ᵥ ((A + D base).adjugate *ᵥ b) = (A + D base) *ᵥ u := by
  obtain ⟨g,g0,dg,hg⟩ := corrected X
  let Z := fun t : ℂ => base + t • X + g t • unitCell
  let w := fun Y : V => (A + D Y).adjugate *ᵥ b
  let v := fun t => w (Z t)
  have z0 : Z 0 = base := by simp [Z,g0]
  have cz : ContinuousAt Z 0 := by
    unfold Z
    exact (continuousAt_const.add (continuousAt_id.smul continuousAt_const)).add
      (dg.continuousAt.smul continuousAt_const)
  have dc : Continuous D := D.continuous_of_finiteDimensional
  have cw : Continuous w :=
    (continuous_const.add dc).matrix_adjugate.matrix_mulVec continuous_const
  have cv : Tendsto v (𝓝[≠] (0:ℂ)) (𝓝 (w base)) := by
    rw [← z0]
    exact ((cw.tendsto (Z 0)).comp cz.tendsto).mono_left nhdsWithin_le_nhds
  have cs : Tendsto (fun t : ℂ => t⁻¹ * g t) (𝓝[≠] 0) (𝓝 (deriv g 0)) := by
    simpa [g0,smul_eq_mul] using dg.hasDerivAt.tendsto_slope_zero
  have mul (C : Mat) : Tendsto (fun t => C *ᵥ v t) (𝓝[≠] (0:ℂ)) (𝓝 (C *ᵥ w base)) :=
    (C.mulVecLin.continuous_of_finiteDimensional.tendsto _).comp cv
  have lim := (mul (D X)).add (cs.smul (mul (D unitCell)))
  let R := A.mulVecLin.ker.map (A + D base).mulVecLin
  have goal : D X *ᵥ w base + (deriv g 0) • (D unitCell *ᵥ w base) ∈ R := by
    refine R.isClosed_of_finiteDimensional.mem_of_tendsto lim ?_
    have good : ∀ᶠ t in 𝓝 (0:ℂ), (hess (Z t)).det ≠ 0 :=
      (cont_hessian.continuousAt.comp cz).eventually_ne (by
        change (hess (Z 0)).det ≠ 0
        rw [z0]
        exact base_nd)
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds good,
      eventually_nhdsWithin_of_eventually_nhds hg] with t ht hd hp
    have hn : t ≠ 0 := ht
    have ev : (A + D (Z t)) *ᵥ v t = 0 := adj_zero A D rep b hp
    have eq : A *ᵥ v t = 0 := by
      by_cases hh : v t = 0
      · rw [hh,Matrix.mulVec_zero]
      exact (kernel_constraint A D rep (Z t) hd (v t) hh ev).1
    apply Submodule.mem_map.mpr
    refine ⟨-(t⁻¹ • v t), A.mulVecLin.ker.neg_mem (A.mulVecLin.ker.smul_mem _ eq), ?_⟩
    change (A + D base) *ᵥ (-(t⁻¹ • v t)) = D X *ᵥ v t + (t⁻¹ * g t) • (D unitCell *ᵥ v t)
    have step : (A + D base) *ᵥ v t + t • (D X *ᵥ v t) + g t • (D unitCell *ᵥ v t) = 0 := by
      unfold Z at ev
      rw [map_add,map_add,map_smul,map_smul,← add_assoc,← add_assoc,Matrix.add_mulVec,
        Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec] at ev
      exact ev
    rw [add_assoc] at step
    rw [Matrix.mulVec_neg,Matrix.mulVec_smul,eq_neg_of_add_eq_zero_left step,
      smul_neg,neg_neg,smul_add,inv_smul_smul₀ hn,mul_smul]
  obtain ⟨u,hu,e⟩ := Submodule.mem_map.mp goal
  exact ⟨deriv g 0,u,hu,e.symm⟩

lemma nontrivial_kernel (W : Submodule ℂ U) (G : W × ℂ →ₗ[ℂ] U) (v : U)
    (hv : v ≠ 0) (av : v ∈ W) (e : G (⟨v,av⟩,0) = 0) : finrank ℂ G.ker ≠ 0 := by
  intro h
  have hz := LinearMap.ker_eq_bot'.mp (Submodule.finrank_eq_zero.mp h) _ e
  have t := congrArg (fun z : W × ℂ => z.1.val) hz
  exact hv t

-- The extra scalar accounts for the one transverse direction. The kernel
-- already contains a nonzero vector, forcing the constant part to vanish.
set_option maxHeartbeats 700000 in
set_option maxRecDepth 4096 in
lemma constant_part (A : Mat) (D : V →ₗ[ℂ] Mat) (rep : ∀ X, perm X = (A + D X).det) :
    A = 0 := by
  obtain ⟨b,hb⟩ := get_vector A D rep
  let v := (A + D base).adjugate *ᵥ b
  have ev : (A + D base) *ᵥ v = 0 := adj_zero A D rep b base_zero
  obtain ⟨av,sur⟩ := kernel_constraint A D rep base base_nd v hb ev
  let W := A.mulVecLin.ker
  let G : W × ℂ →ₗ[ℂ] U :=
    ((A + D base).mulVecLin.comp W.subtype).coprod (LinearMap.toSpanSingleton ℂ U (D unitCell *ᵥ v))
  have g (u : W) (c : ℂ) : G (u,c) = (A + D base) *ᵥ u.val + c • (D unitCell *ᵥ v) := rfl
  have onto : Function.Surjective G := by
    intro z
    obtain ⟨X,rfl⟩ := sur z
    obtain ⟨c,u,hu,e⟩ := tangent A D rep b X
    refine ⟨(⟨u,hu⟩,-c),?_⟩
    rw [g]
    change (A + D base) *ᵥ u + -c • (D unitCell *ᵥ v) = D X *ᵥ v
    change D X *ᵥ v + c • (D unitCell *ᵥ v) = (A + D base) *ᵥ u at e
    rw [← e,neg_smul,add_neg_cancel_right]
  have nz : finrank ℂ G.ker ≠ 0 := by
    apply nontrivial_kernel W G v hb av
    rw [g,zero_smul,add_zero]
    exact ev
  have du : finrank ℂ U = 8 := by simp [U]
  have r := G.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,du,finrank_prod,finrank_self] at r
  have w : finrank ℂ W ≤ finrank ℂ U := W.finrank_le
  have eq : W = ⊤ := Submodule.eq_top_of_finrank_eq (show finrank ℂ W = finrank ℂ U by omega)
  apply Matrix.mulVec_injective
  funext z
  rw [Matrix.zero_mulVec]
  exact (show z ∈ W by rw [eq]; exact Submodule.mem_top)

theorem impossible (A : Mat) (D : V →ₗ[ℂ] Mat) (rep : ∀ X, perm X = (A + D X).det) : False := by
  have a0 := constant_part A D rep
  let Y := base + unitCell
  have six : (D Y).det = 6 := by simpa [a0] using (rep Y).symm.trans step_one
  have e := rep ((2:ℂ) • Y)
  rw [homogeneous,map_smul,a0,zero_add,Matrix.det_smul,six] at e
  unfold Y at e
  rw [step_one] at e
  norm_num at e

theorem no_eight (A : Matrix (Fin 8) (Fin 8) ℂ)
    (B : Fin 4 → Fin 4 → Matrix (Fin 8) (Fin 8) ℂ) :
    ¬ ∀ X : Matrix (Fin 4) (Fin 4) ℂ, (∑ σ : Equiv.Perm (Fin 4), ∏ i, X i (σ i)) =
      (A + ∑ i, ∑ j, X i j • B i j).det := by
  intro hp
  let D : V →ₗ[ℂ] Matrix (Fin 8) (Fin 8) ℂ :=
    { toFun := fun x => ∑ i, ∑ j, x (i,j) • B i j
      map_add' := by
        intro x y
        simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
      map_smul' := by
        intro t x
        simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply] }
  have repr (x : V) : perm x = (A + D x).det := hp (fun i j => x (i,j))
  exact impossible A D repr

theorem nine (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (B : Fin 4 → Fin 4 → Matrix (Fin n) (Fin n) ℂ)
    (hp : ∀ X : Matrix (Fin 4) (Fin 4) ℂ, (∑ σ : Equiv.Perm (Fin 4), ∏ i, X i (σ i)) =
      (A + ∑ i, ∑ j, X i j • B i j).det) : 9 ≤ n := by
  have lo := lower_bound n A B hp
  by_contra! hn
  have eq : n = 8 := by omega
  subst n
  exact no_eight A B hp

end
end PermFour

theorem OG.S48d1f4f184cb29ab9024f1eab07a5154 :
    ∀ n : ℕ, n ≤ 8 → ∀ (A : Matrix (Fin n) (Fin n) ℂ) (B : Fin 4 → Fin 4 → Matrix (Fin n) (Fin n) ℂ), ¬ ∀ X : Matrix (Fin 4) (Fin 4) ℂ, (∑ σ : Equiv.Perm (Fin 4), ∏ i, X i (σ i)) = (A + ∑ i, ∑ j, X i j • B i j).det := by
  intro n hn A B hp
  have lo := PermFour.nine n A B hp
  omega
