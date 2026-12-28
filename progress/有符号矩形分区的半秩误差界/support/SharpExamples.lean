import HalfRank

/-! Concrete endpoint tests for the strengthened bound. Checked over integers. -/
open Finset
namespace SignedPartition

def sharp {n m : ℕ} (S T : Fin m → Finset (Fin n))
    (H : Fin n → Fin n → ℤ) (s : Fin m → ℤ) (E : ℤ) : Prop :=
  (∀ x y, ∃! i, x ∈ S i ∧ y ∈ T i) ∧
  (∀ x y, H x y ^ 2 = 1) ∧ (∀ i, s i ^ 2 = 1) ∧
  (∀ y z, (∑ x, H x y * H x z) = if y = z then (n : ℤ) else 0) ∧
  (∑ i, ∑ x ∈ S i, ∑ y ∈ T i, if H x y = s i then (0 : ℤ) else 1) = E ∧
  ((n : ℤ)^2 - 2*E)^2 = (↑((m + 1) / 2) : ℤ) * (n : ℤ)^3

-- Empty labels are not needed in any of the examples.
def regular (x y : Fin 4) : ℤ := if x = y then -1 else 1

theorem sharp_one :
    sharp (fun _ : Fin 1 => univ) (fun _ => univ) regular (fun _ => 1) 4 := by
  unfold sharp ExistsUnique
  decide

theorem sharp_two :
    sharp (fun i : Fin 2 => if i = 0 then {0,1} else {2,3})
      (fun _ => univ) regular (fun _ => 1) 4 := by
  unfold sharp ExistsUnique
  decide

theorem sharp_three :
    sharp (n := 2) (m := 3)
      ![{0}, {1}, {1}] ![univ, {0}, {1}]
      (fun i j => if i = 1 ∧ j = 1 then -1 else 1) ![1,1,-1] 0 := by
  unfold sharp ExistsUnique
  decide

end SignedPartition
