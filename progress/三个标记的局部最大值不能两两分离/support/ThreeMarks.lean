import Mathlib

/-!
A constructive lower bound for the three-mark problem in the published family
dae5485ed3a3. The masks, opening rectangle, and mark indices are taken from
the family member bcc1da7ca12e. The accompanying enumeration checks optimality.
https://opengoat.com/c/pnp/t/bcc1da7ca12ea5184ee4d993fb42d21f923e11b1f3d76e6dc12461db5f19c35b.json
Formalized with Codex assistance.
-/

namespace ThreeMarks

abbrev Block := Finset (Fin 25) × Finset (Fin 30)
abbrev Cell := Fin 25 × Fin 30

def masks : List ℕ :=
  [34636833, 35719234, 37884036, 42213640, 50872848,
   69345793, 71581730, 76022852, 83921032, 68227344,
   138938625, 142643714, 151068708, 135413832, 136578192,
   276906113, 285345026, 269748740, 271061032, 272670800,
   553914433, 538452098, 539017476, 541132296, 545392688]

def opening : Block := ({0, 1, 5, 6, 13, 23}, {2, 4, 7, 8, 12, 19, 23, 24, 28})

def b3 : Block := ({7, 11, 14, 17, 19, 21}, {0, 3, 5, 8, 14, 16, 17, 24, 25})
def b4 : Block := ({4, 8, 9, 17, 18, 22}, {0, 1, 6, 10, 13, 17, 22, 23, 27})
def b5 : Block := ({2, 3, 10, 12, 20, 24}, {1, 9, 10, 14, 15, 20, 21, 26, 28})

def cells (b : Block) : Finset Cell := b.1 ×ˢ b.2

def fresh (b : Block) : Finset Cell := cells b \ cells opening

def eligible (p : Cell) (b : Block) : Prop :=
  let z := fun (i : Fin 25) (j : Fin 30) => (masks.getD i.val 0).testBit j.val = false
  p ∈ cells b ∧ 0 ∉ b.1 ∧
  (∀ i ∈ b.1, ∀ j ∈ b.2, z i j) ∧
  (∀ i, (∀ j ∈ b.2, z i j) → i ∈ b.1) ∧
  (∀ j, (∀ i ∈ b.1, z i j) → j ∈ b.2)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem eligibleTriple :
    eligible (14,24) b3 ∧ eligible (17,27) b4 ∧ eligible (20,9) b5 := by
  refine ⟨?_, ?_, ?_⟩ <;> dsimp only [eligible] <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem individualGains :
    (fresh b3).card = 54 ∧ (fresh b4).card = 54 ∧ (fresh b5).card = 54 := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem jointGain : (fresh b3 ∪ fresh b4 ∪ fresh b5).card = 160 := by decide

end ThreeMarks

