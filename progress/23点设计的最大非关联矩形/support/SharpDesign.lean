import Mathlib
-- Local strengthening, developed with Codex.
namespace Blocks23
open Finset Matrix
abbrev Pt := Fin 23
abbrev Block := Fin 253
abbrev V := Finset Pt
abbrev Design := Block → V
abbrev K := ZMod 2

def freq (S : Design) (U : V) : ℕ := (univ.filter (fun b => U ⊆ S b)).card
def hits (S : Design) (T : V) (b : Block) := (T ∩ S b).card

variable (S : Design)
variable (size : ∀ b, (S b).card = 7)
variable (unique4 : ∀ U : V, U.card = 4 → ∃! b, U ⊆ S b)

include size in
lemma down (k r : ℕ) (h : ∀ U : V, U.card = k+1 → freq S U = r)
    (U : V) (hu : U.card = k) :
    freq S U * (7-k) = (23-k)*r := by
  let f (b : Block) (x : Pt) : ℕ := if insert x U ⊆ S b then 1 else 0
  have rows (b : Block) :
      ∑ x ∈ Uᶜ, f b x = (if U ⊆ S b then 1 else 0) * (7-k) := by
    unfold f
    rw [← Finset.card_filter]
    by_cases hb : U ⊆ S b
    · have eq : Uᶜ.filter (fun x => insert x U ⊆ S b) = S b \ U := by
        ext x
        simp [Finset.insert_subset_iff,hb,and_comm]
      rw [eq,card_sdiff_of_subset hb,size,hu,ite_eq_left hb,one_mul]
    · simp [Finset.insert_subset_iff,hb]
  have cols (x : Pt) (hx : x ∈ Uᶜ) : ∑ b, f b x = r := by
    unfold f
    rw [← Finset.card_filter]
    exact h _ ((card_insert_of_notMem (mem_compl.mp hx)).trans (by rw [hu]))
  calc
    _ = ∑ b, ∑ x ∈ Uᶜ, f b x := by
      simp_rw [rows]
      rw [← Finset.sum_mul,← Finset.card_filter]
      rfl
    _ = ∑ x ∈ Uᶜ, r := by rw [sum_comm];exact sum_congr rfl cols
    _ = _ := by simp [card_compl, Pt,hu]

include unique4 in
lemma four (U : V) (hu : U.card = 4) : freq S U = 1 := by
  obtain ⟨b,hb,ub⟩ := unique4 U hu
  unfold freq
  rw [card_eq_one]
  exact ⟨b,by ext c; simp only [mem_filter,mem_univ,true_and,mem_singleton]; exact ⟨ub c,fun e => e.symm ▸ hb⟩⟩

include unique4 size in
lemma three (U : V) (hu : U.card = 3) : freq S U = 5 := by
  have := down S size 3 1 (four S unique4) U hu
  omega

include unique4 size in
lemma two (U : V) (hu : U.card = 2) : freq S U = 21 := by
  have := down S size 2 5 (three S size unique4) U hu
  omega

include unique4 size in
lemma one (U : V) (hu : U.card = 1) : freq S U = 77 := by
  have := down S size 1 21 (two S size unique4) U hu
  omega

-- Count incident pairs (k-subset, block) in either order.
lemma moment (k r : ℕ) (h : ∀ U : V, U.card = k → freq S U = r) (T : V) :
    ∑ b, (hits S T b).choose k = T.card.choose k * r := by
  let f (b : Block) (U : V) : ℕ := if U ⊆ S b then 1 else 0
  have row (b : Block) :
      (hits S T b).choose k = ∑ U ∈ powersetCard k T, f b U := by
    unfold f hits
    rw [← card_powersetCard,← card_filter]
    congr 1
    ext U
    simp only [mem_powersetCard,mem_filter,subset_inter_iff]
    tauto
  simp_rw [row]
  rw [sum_comm]
  calc
    _ = ∑ _U ∈ powersetCard k T, r := by
      apply sum_congr rfl
      intro U hU
      unfold f
      rw [← card_filter]
      exact h U (mem_powersetCard.mp hU).2
    _ = _ := by simp [card_powersetCard]


def avoid (A : V) := univ.filter (fun b => Disjoint A (S b))

-- Inclusion-exclusion truncated after four terms gives a one-sided
-- count, and it is exact when there are at most four points.
include size unique4 in
lemma miss (A : V) :
    (avoid S A).card + A.card.choose 1 * 77 + A.card.choose 3 * 5 ≤
      253 + A.card.choose 2 * 21 + A.card.choose 4 * 1 := by
  have per (b : Block) :
      (if Disjoint A (S b) then 1 else 0) + (hits S A b).choose 1 +
        (hits S A b).choose 3 ≤
      1 + (hits S A b).choose 2 + (hits S A b).choose 4 := by
    have h : Disjoint A (S b) ↔ hits S A b = 0 := by
      rw [hits,card_eq_zero,disjoint_iff_inter_eq_empty]
    simp only [h]
    have bound : hits S A b ≤ 7 := (card_le_card inter_subset_right).trans (size b).le
    generalize hits S A b = r at bound ⊢
    interval_cases r <;> decide
  have k := Finset.sum_le_sum (s := univ) (fun b _ => per b)
  simp only [sum_add_distrib, ← card_filter, sum_const, smul_eq_mul, card_univ,
    Block,Fintype.card_fin,Nat.mul_one] at k
  rw [moment S 1 77 (one S size unique4),moment S 3 5 (three S size unique4),
    moment S 2 21 (two S size unique4),moment S 4 1 (four S unique4)] at k
  exact k

include size unique4 in
lemma bound (A : V) : A.card * (avoid S A).card ≤ 240 := by
  by_cases small : A.card ≤ 7
  · have z := miss S size unique4 A
    generalize A.card = t at small z ⊢
    interval_cases t <;> norm_num [Nat.choose] at z ⊢ <;> omega
  obtain ⟨B,sub,k⟩ := exists_subset_card_eq (le_of_not_ge small)
  have cnt := miss S size unique4 B
  rw [k] at cnt
  norm_num [Nat.choose] at cnt
  have h : avoid S A ⊆ avoid S B :=
    fun b hb => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2.mono_left sub⟩
  have ha := card_le_card h
  by_cases hem : (avoid S A).Nonempty
  · obtain ⟨b,hb⟩ := hem
    have hu := card_union_of_disjoint (mem_filter.mp hb).2
    have cf := Finset.card_le_univ (A ∪ S b)
    rw [hu,size,show Fintype.card Pt = 23 by simp [Pt]] at cf
    exact (Nat.mul_le_mul (by omega : A.card ≤ 16) (by omega : (avoid S A).card ≤ 15)).trans (by decide)
  · rw [not_nonempty_iff_eq_empty.mp hem, card_empty, mul_zero]; omega

include size unique4 in
lemma miss_small (A : V) (ha : A.card ≤ 4) :
    (avoid S A).card + A.card.choose 1 * 77 + A.card.choose 3 * 5 =
      253 + A.card.choose 2 * 21 + A.card.choose 4 * 1 := by
  have per (b : Block) :
      (if Disjoint A (S b) then 1 else 0) + (hits S A b).choose 1 +
        (hits S A b).choose 3 =
      1 + (hits S A b).choose 2 + (hits S A b).choose 4 := by
    have h : Disjoint A (S b) ↔ hits S A b = 0 := by
      rw [hits,card_eq_zero,disjoint_iff_inter_eq_empty]
    simp only [h]
    have bound : hits S A b ≤ 4 := (card_le_card inter_subset_left).trans ha
    generalize hits S A b = r at bound ⊢
    interval_cases r <;> decide
  have k := Finset.sum_congr (s₁ := univ) rfl (fun b _ => per b)
  simp only [sum_add_distrib, ← card_filter, sum_const, smul_eq_mul, card_univ,
    Block,Fintype.card_fin,Nat.mul_one] at k
  rw [moment S 1 77 (one S size unique4),moment S 3 5 (three S size unique4),
    moment S 2 21 (two S size unique4),moment S 4 1 (four S unique4)] at k
  exact k

include size unique4 in
theorem tight (A : V) : A.card * (avoid S A).card = 240 ↔ A.card = 2 ∨ A.card = 3 := by
  constructor
  · intro eq
    by_cases sm : A.card ≤ 7
    · have q := miss S size unique4 A
      generalize A.card = n at eq sm q ⊢
      interval_cases n <;> norm_num [Nat.choose] at q <;> omega
    obtain ⟨B,hB,k⟩ := exists_subset_card_eq (le_of_not_ge sm)
    have h := miss S size unique4 B
    rw [k] at h
    norm_num [Nat.choose] at h
    have sub : avoid S A ⊆ avoid S B :=
      fun b hb => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2.mono_left hB⟩
    have ca := card_le_card sub
    have p : (avoid S A).Nonempty := card_pos.mp (Nat.pos_of_ne_zero
      (by intro z; simp [z] at eq))
    obtain ⟨b,hb⟩ := p
    have hu := card_union_of_disjoint (mem_filter.mp hb).2
    have cf := Finset.card_le_univ (A ∪ S b)
    rw [hu,size,show Fintype.card Pt = 23 by simp [Pt]] at cf
    have ha : A.card = 16 := by
      by_contra ne
      have := Nat.mul_le_mul (by omega : A.card ≤ 15) (by omega : (avoid S A).card ≤ 15)
      omega
    have cc : (Aᶜ).card = 7 := by simp [card_compl,Pt,ha]
    obtain ⟨U,hU,h4⟩ := exists_subset_card_eq (s := Aᶜ) (n := 4) (by omega)
    have su : avoid S A ⊆ (univ.filter (fun b => U ⊆ S b)) := by
      intro d hd
      have incl : S d ⊆ Aᶜ := by
        intro i hi
        apply mem_compl.mpr
        exact fun e => Finset.disjoint_left.mp (mem_filter.mp hd).2 e hi
      have same : S d = Aᶜ := Finset.eq_of_subset_of_card_le incl (by rw [size,cc])
      exact mem_filter.mpr ⟨mem_univ _,same.symm ▸ hU⟩
    have few : (avoid S A).card ≤ 1 := (card_le_card su).trans (four S unique4 U h4).le
    rw [ha] at eq
    omega
  · intro h
    have q := miss_small S size unique4 A (by omega)
    rcases h with h|h <;> rw [h] at q ⊢ <;> norm_num [Nat.choose] at q ⊢ <;> omega
end Blocks23
#print axioms Blocks23.tight
