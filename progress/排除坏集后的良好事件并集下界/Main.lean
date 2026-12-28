import Mathlib

-- Formalized with Codex assistance.
theorem OG.S3193d79938e5d620a8d346b41da44e7d :
    ∀ (I Ω : Type) [DecidableEq I] [DecidableEq Ω] (s : Finset I)
      (G B : I → Finset Ω) (N h b w : ℕ),
      N ≤ 4*s.card → 2*s.card ≤ N → 3*N ≤ 8*h → 16*b ≤ N →
      (∀ i ∈ s, h*N*w ≤ (G i).card) →
      (∀ i ∈ s, (B i).card ≤ b*N*w) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → (G i ∩ G j).card ≤ h*w) →
      N^3*w ≤ 32 * ((s.biUnion G) \ (s.biUnion B)).card := by
  intro I Ω _ _ s G B N h b w hmin hmax hratio hbad size bad overlaps
  classical
  let privatePart := fun i => G i \ ((s.erase i).biUnion G)
  have separate : (↑s : Set I).PairwiseDisjoint privatePart := by
    intro i hi j hj hne
    refine Finset.disjoint_left.mpr ?_
    intro a ai aj
    exact (Finset.mem_sdiff.mp ai).2 (Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_erase.mpr ⟨hne.symm, hj⟩, (Finset.mem_sdiff.mp aj).1⟩)
  have each (i : I) (hi : i ∈ s) : h*N*w ≤ 2*(privatePart i).card := by
    let overlap := fun j => G i ∩ G j
    have cover : G i ∩ (s.erase i).biUnion G ⊆ (s.erase i).biUnion overlap := by
      intro x hx
      obtain ⟨left, right⟩ := Finset.mem_inter.mp hx
      obtain ⟨j,hj,hxj⟩ := Finset.mem_biUnion.mp right
      exact Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_inter.mpr ⟨left,hxj⟩⟩
    have loss : (G i ∩ (s.erase i).biUnion G).card ≤ s.card * (h*w) := calc
      _ ≤ ((s.erase i).biUnion overlap).card := Finset.card_le_card cover
      _ ≤ ∑ j ∈ s.erase i, (overlap j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ s.erase i, h*w := by
        refine Finset.sum_le_sum ?_
        intro j hj
        obtain ⟨hne, hj'⟩ := Finset.mem_erase.mp hj
        exact overlaps i hi j hj' hne.symm
      _ = (s.erase i).card * (h*w) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.erase_subset _ _))
    have scale : 2*(s.card*(h*w)) ≤ h*N*w := by
      calc
        _ = 2*s.card*(h*w) := by ring
        _ ≤ N*(h*w) := Nat.mul_le_mul_right _ hmax
        _ = _ := by ring
    have split := Finset.card_sdiff_add_card_inter (G i) ((s.erase i).biUnion G)
    have enough := size i hi
    unfold privatePart
    omega
  have inside : s.biUnion privatePart ⊆ s.biUnion G := by
    intro x hx
    obtain ⟨i,hi,hix⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨i,hi,(Finset.mem_sdiff.mp hix).1⟩
  have goodSize : s.card * (h*N*w) ≤ 2*(s.biUnion G).card := calc
    _ = ∑ _i ∈ s, h*N*w := by simp
    _ ≤ ∑ i ∈ s, 2*(privatePart i).card := Finset.sum_le_sum each
    _ = 2*(s.biUnion privatePart).card := by rw [Finset.card_biUnion separate, Finset.mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_card inside)
  have badSize : (s.biUnion B).card ≤ s.card*(b*N*w) := calc
    _ ≤ ∑ i ∈ s, (B i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ s, b*N*w := Finset.sum_le_sum bad
    _ = _ := by simp
  have margin : 2*N + 16*b ≤ 8*h := by omega
  have all : N^3*w + 32*((s.biUnion B).card) ≤ 32*(s.biUnion G).card := calc
    _ ≤ 4*s.card*(N*N*w) + 32*(s.card*(b*N*w)) := by
      rw [show N^3*w = N*(N*N*w) by ring]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ hmin) (Nat.mul_le_mul_left _ badSize)
    _ = 2*s.card*(2*N+16*b)*(N*w) := by ring
    _ ≤ 2*s.card*(8*h)*(N*w) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ margin)
    _ = 16*(s.card*(h*N*w)) := by ring
    _ ≤ 32*(s.biUnion G).card := by omega
  have diff := Finset.card_le_card_sdiff_add_card (s := s.biUnion G) (t := s.biUnion B)
  omega

