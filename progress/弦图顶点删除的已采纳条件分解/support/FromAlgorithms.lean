import Combined
import KernelReduction

-- Conditional on both graph algorithms, including their time bounds and correctness.
theorem reduction_from_algorithms (find : GraphKernel.Modulator) (reduce : GraphKernel.Reduce) :
let enc := fun p : List Bool × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.2 ++ p.1;
let Q := ({p : List Bool × ℕ | ∃ (v : ℕ) (x : Fin (v * (v - 1) / 2) → Bool), p.1 = List.ofFn x ∧ ∃ S : Finset (Fin v), S.card ≤ p.2 ∧ ∀ (m : ℕ) (c : Fin m → Fin v), 4 ≤ m → Function.Injective c → (∀ i : Fin m, c i ∉ S) → ¬ (∀ i j : Fin m, ((((c i : ℕ) < (c j : ℕ) ∧ (List.ofFn x).getD ((c j : ℕ) * ((c j : ℕ) - 1) / 2 + (c i : ℕ)) false = true) ∨ ((c j : ℕ) < (c i : ℕ) ∧ (List.ofFn x).getD ((c i : ℕ) * ((c i : ℕ) - 1) / 2 + (c j : ℕ)) false = true)) ↔ (((i : ℕ) + 1) % m = (j : ℕ) ∨ ((j : ℕ) + 1) % m = (i : ℕ))))} : Set (List Bool × ℕ));
∃ (f : (List Bool × ℕ) → (List Bool × ℕ)) (B : ℕ → ℕ) (μ : (List Bool × ℕ) → ℕ) (c : ℕ), Monotone B ∧ PEqualNP.CircuitLowerBounds.ComputableWithin enc enc f (fun p => c * ((enc p).length + 1) ^ c) ∧
(∀ p, (enc (f p)).length ≤ (enc p).length) ∧ (∀ p, (f p).2 ≤ p.2) ∧ (∀ p, p ∈ Q ↔ f p ∈ Q) ∧
(∀ p, μ p ≤ ((enc p).length + 1)^2) ∧
∀ p, (f p = p ∧ p.1.length ≤ B p.2) ∨ μ (f p) < μ p :=
  chordal_reduction_of_graph_kernel (kernel_of_modulator find reduce)
