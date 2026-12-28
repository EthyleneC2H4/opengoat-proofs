import Mathlib
import PEqualNP.Defs.CircuitLowerBounds

-- Formalization prepared with Codex assistance.
-- The empty adjacency string represents both zero and one vertex.
-- Starting every graph at one vertex makes its word length unambiguous.
private theorem tri_lt (a b : ℕ) (h : a < b) :
    (a + 1) * a / 2 < (b + 1) * b / 2 := by
  have he : (a + 1) * a + 2 ≤ (b + 1) * b := by
    have hb : a + 1 ≤ b := h
    have hmul := Nat.mul_le_mul (Nat.succ_le_succ hb) hb
    nlinarith
  omega

private theorem tri_unique {a b : ℕ}
    (h : (a + 1) * a / 2 = (b + 1) * b / 2) : a = b := by
  rcases lt_trichotomy a b with lt | eq | gt
  · exact (ne_of_lt (tri_lt a b lt) h).elim
  · exact eq
  · exact (ne_of_lt (tri_lt b a gt) h.symm).elim

private theorem no_two (v : ℕ) : v * (v - 1) / 2 ≠ 2 := by
  by_cases hv : v ≤ 2
  · interval_cases v <;> decide
  · have t := Nat.mul_le_mul (show 3 ≤ v by omega) (show 2 ≤ v - 1 by omega)
    omega


theorem OG.Split.S31a288cd1932ed2840e8750fc09792d5 :
(let enc := fun p : List Bool × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.2 ++ p.1;
let Graph := Σ n : ℕ, (Fin ((n + 1) * n / 2) → Bool);
let pack := fun d : Graph × ℕ => (List.ofFn d.1.2, d.2);
let code := fun d : Graph × ℕ => enc (pack d);
let OK := fun (v : ℕ) (bits : List Bool) (k : ℕ) => ∃ S : Finset (Fin v), S.card ≤ k ∧ ∀ (m : ℕ) (c : Fin m → Fin v), 4 ≤ m → Function.Injective c → (∀ i : Fin m, c i ∉ S) → ¬ (∀ i j : Fin m, ((((c i : ℕ) < (c j : ℕ) ∧ bits.getD ((c j : ℕ) * ((c j : ℕ) - 1) / 2 + (c i : ℕ)) false = true) ∨ ((c j : ℕ) < (c i : ℕ) ∧ bits.getD ((c i : ℕ) * ((c i : ℕ) - 1) / 2 + (c j : ℕ)) false = true)) ↔ (((i : ℕ) + 1) % m = (j : ℕ) ∨ ((j : ℕ) + 1) % m = (i : ℕ))));
let good := fun d : Graph × ℕ => OK (d.1.1 + 1) (pack d).1 d.2;
∃ (g : Graph × ℕ → Graph × ℕ) (b : ℕ → ℕ) (c : ℕ),
  PEqualNP.CircuitLowerBounds.ComputableWithin code code g (fun d => c * ((code d).length + 1)^c) ∧
  (∀ d, good d ↔ good (g d)) ∧ (∀ d, (g d).2 ≤ d.2) ∧ ∀ d, (g d).1.1 ≤ b d.2) →
(let enc := fun p : List Bool × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.2 ++ p.1;
let Graph := Σ n : ℕ, (Fin ((n + 1) * n / 2) → Bool);
let pack := fun d : Graph × ℕ => (List.ofFn d.1.2, d.2);
let code := fun d : Graph × ℕ => enc (pack d);
∀ (g : Graph × ℕ → Graph × ℕ) (c : ℕ),
  PEqualNP.CircuitLowerBounds.ComputableWithin code code g (fun d => c * ((code d).length + 1)^c) →
  ∃ (h : List Bool × ℕ → List Bool × ℕ) (e : ℕ),
    PEqualNP.CircuitLowerBounds.ComputableWithin enc enc h (fun p => e * ((enc p).length + 1)^e) ∧
    (∀ d, h (pack d) = pack (g d)) ∧
    ∀ p, (¬ ∃ d, pack d = p) → h p = ([false, false], 0)) →
(let enc := fun p : List Bool × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.2 ++ p.1;
∀ (h : List Bool × ℕ → List Bool × ℕ) (e : ℕ),
  PEqualNP.CircuitLowerBounds.ComputableWithin enc enc h (fun p => e * ((enc p).length + 1)^e) →
  ∃ c : ℕ, PEqualNP.CircuitLowerBounds.ComputableWithin enc enc
    (fun p => if (enc (h p)).length < (enc p).length then h p else p)
    (fun p => c * ((enc p).length + 1)^c)) →
(let enc := fun p : List Bool × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.2 ++ p.1;
let Q := ({p : List Bool × ℕ | ∃ (v : ℕ) (x : Fin (v * (v - 1) / 2) → Bool), p.1 = List.ofFn x ∧ ∃ S : Finset (Fin v), S.card ≤ p.2 ∧ ∀ (m : ℕ) (c : Fin m → Fin v), 4 ≤ m → Function.Injective c → (∀ i : Fin m, c i ∉ S) → ¬ (∀ i j : Fin m, ((((c i : ℕ) < (c j : ℕ) ∧ (List.ofFn x).getD ((c j : ℕ) * ((c j : ℕ) - 1) / 2 + (c i : ℕ)) false = true) ∨ ((c j : ℕ) < (c i : ℕ) ∧ (List.ofFn x).getD ((c i : ℕ) * ((c i : ℕ) - 1) / 2 + (c j : ℕ)) false = true)) ↔ (((i : ℕ) + 1) % m = (j : ℕ) ∨ ((j : ℕ) + 1) % m = (i : ℕ))))} : Set (List Bool × ℕ));
∃ (f : (List Bool × ℕ) → (List Bool × ℕ)) (B : ℕ → ℕ) (μ : (List Bool × ℕ) → ℕ) (c : ℕ), Monotone B ∧ PEqualNP.CircuitLowerBounds.ComputableWithin enc enc f (fun p => c * ((enc p).length + 1) ^ c) ∧
(∀ p, (enc (f p)).length ≤ (enc p).length) ∧ (∀ p, (f p).2 ≤ p.2) ∧ (∀ p, p ∈ Q ↔ f p ∈ Q) ∧
(∀ p, μ p ≤ ((enc p).length + 1)^2) ∧
∀ p, (f p = p ∧ p.1.length ≤ B p.2) ∨ μ (f p) < μ p) := by
  intro kernel extend guard enc Q
  let Graph := Σ n : ℕ, (Fin ((n + 1) * n / 2) → Bool)
  let pack := fun d : Graph × ℕ => (List.ofFn d.1.2, d.2)
  let OK := fun (v : ℕ) (bits : List Bool) (k : ℕ) => ∃ S : Finset (Fin v), S.card ≤ k ∧ ∀ (m : ℕ) (c : Fin m → Fin v), 4 ≤ m → Function.Injective c → (∀ i : Fin m, c i ∉ S) → ¬ (∀ i j : Fin m, ((((c i : ℕ) < (c j : ℕ) ∧ bits.getD ((c j : ℕ) * ((c j : ℕ) - 1) / 2 + (c i : ℕ)) false = true) ∨ ((c j : ℕ) < (c i : ℕ) ∧ bits.getD ((c i : ℕ) * ((c i : ℕ) - 1) / 2 + (c j : ℕ)) false = true)) ↔ (((i : ℕ) + 1) % m = (j : ℕ) ∨ ((j : ℕ) + 1) % m = (i : ℕ))))
  let good := fun d : Graph × ℕ => OK (d.1.1 + 1) (pack d).1 d.2
  have represent (p : List Bool × ℕ) (hp : p ∈ Q) : ∃ d, pack d = p := by
    obtain ⟨v, x, hx, _⟩ := hp
    cases v with
    | zero =>
      refine ⟨(⟨0, fun _ => false⟩, p.2), Prod.ext ?_ rfl⟩
      have hn : p.1 = [] := List.eq_nil_of_length_eq_zero (by rw [hx]; simp)
      rw [hn]
      apply List.eq_nil_of_length_eq_zero
      simp [pack]
    | succ n =>
      exact ⟨(⟨n,x⟩,p.2), Prod.ext hx.symm rfl⟩
  have bad : (([false, false], 0) : List Bool × ℕ) ∉ Q := by
    rintro ⟨v, x, hx, _⟩
    have he := congrArg List.length hx
    rw [List.length_ofFn] at he
    exact no_two v he.symm
  have semantic (d : Graph × ℕ) : pack d ∈ Q ↔ good d := by
    constructor
    · rintro ⟨v, x, hx, hxok⟩
      have he := congrArg List.length hx
      change (List.ofFn d.1.2).length = _ at he
      rw [List.length_ofFn, List.length_ofFn] at he
      change OK (d.1.1 + 1) (pack d).1 d.2
      cases v with
      | zero =>
        have hi : d.1.1 = 0 := tri_unique (b := 0) he
        rw [hi]
        refine ⟨∅, by simp, ?_⟩
        intro m c hm inj
        have lt := Fintype.card_le_of_injective c inj
        simp only [Fintype.card_fin] at lt
        omega
      | succ n =>
        have hi : d.1.1 = n := tri_unique (b := n) he
        rw [hi, hx]
        exact hxok
    · exact fun h => ⟨d.1.1 + 1, d.1.2, rfl, h⟩
  obtain ⟨g, bound, a, algo, equiv, budget, size⟩ := kernel
  obtain ⟨h, e, machine, onGraph, onOther⟩ := extend g a algo
  obtain ⟨c, checked⟩ := guard h e machine
  -- No monotonicity is required of the graph kernel's vertex bound.
  let bitCap := fun j => (bound j + 1) * bound j
  let prefixLen := fun j => (PEqualNP.CircuitLowerBounds.encodeNat j).length
  let B (k : ℕ) := (Finset.range (k+1)).sup bitCap + 2 +
    (Finset.range (k+1)).sup prefixLen
  have mono : Monotone B := by
    intro i j hij
    have sub := Finset.range_mono (Nat.succ_le_succ hij)
    exact Nat.add_le_add (Nat.add_le_add_right (Finset.sup_mono sub) 2) (Finset.sup_mono sub)
  have properties (p : List Bool × ℕ) : (h p).2 ≤ p.2 ∧
      (p ∈ Q ↔ h p ∈ Q) ∧ (h p).1.length ≤ (Finset.range (p.2+1)).sup bitCap + 2 := by
    by_cases hp : ∃ d, pack d = p
    · obtain ⟨d, rfl⟩ := hp
      rw [onGraph]
      refine ⟨budget d, (semantic d).trans ((equiv d).trans (semantic (g d)).symm), ?_⟩
      have hs : (g d).1.1 ≤ bound d.2 := size d
      have hmul := Nat.mul_le_mul (Nat.succ_le_succ hs) hs
      have hb : bitCap d.2 ≤ (Finset.range (d.2+1)).sup bitCap :=
        Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self d.2))
      change (List.ofFn (g d).1.2).length ≤ (Finset.range (d.2+1)).sup bitCap + 2
      rw [List.length_ofFn]
      exact (Nat.div_le_self _ _).trans (hmul.trans (hb.trans (Nat.le_add_right _ _)))
    · rw [onOther p hp]
      have hn : p ∉ Q := fun hh => hp (represent p hh)
      exact ⟨Nat.zero_le _, iff_of_false hn bad, Nat.le_add_left 2 _⟩
  let μ := fun p => (enc p).length
  let f := fun p => if μ (h p) < μ p then h p else p
  refine ⟨f, B, μ, c, mono, checked, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    change μ (f p) ≤ μ p
    dsimp only [f]
    split
    · exact Nat.le_of_lt (by assumption)
    · exact le_rfl
  · intro p
    dsimp only [f]
    split
    · exact (properties p).1
    · exact le_rfl
  · intro p
    dsimp only [f]
    split
    · exact (properties p).2.1
    · exact Iff.rfl
  · intro p
    change μ p ≤ (μ p + 1)^2
    nlinarith
  · intro p
    dsimp only [f]
    split
    · exact Or.inr (by assumption)
    · rename_i noGain
      refine Or.inl ⟨rfl, ?_⟩
      have hpre : prefixLen (h p).2 ≤ (Finset.range (p.2+1)).sup prefixLen :=
        Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le (properties p).1))
      have hb := (properties p).2.2
      have hh : μ (h p) ≤ B p.2 := by
        dsimp only [μ, enc]
        rw [List.length_append, Nat.add_comm]
        exact Nat.add_le_add hb hpre
      have hin : p.1.length ≤ μ p := by
        dsimp only [μ, enc]
        rw [List.length_append]
        exact Nat.le_add_left _ _
      exact hin.trans ((Nat.le_of_not_gt noGain).trans hh)
