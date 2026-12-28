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
