import Mathlib

-- Formalized with Codex assistance.
theorem OG.S4a9a012538a214c59ca4fdf2a538ea29 :
    ∀ (A B : Type) (op : B → A → A → A) (D S : List A) (r : A → ℕ)
      (P : List A → A → List A → ℕ → ℕ → Prop),
      S.Nodup → S ⊆ D →
      (∀ v ∈ D, v ∈ S ∨ ∃ b x y, x ∈ D ∧ y ∈ D ∧
        r x < r v ∧ r y < r v ∧ op b x y = v) →
      (∀ T i v, i < D.length → T[i]? = some v → P T v T 0 1) →
      (∀ T U V x y b a c, P T x U a (a+1) → P U y V c (c+1) →
        P T (op b x y) (op b x y :: V) (a+c+1) (a+c+2)) →
      ∀ v ∈ D, ∃ T j, S.length+j ≤ D.length ∧ P S v T j (j+1) := by
  intro A B op D S r P hnod hsub gates ref step
  classical
  have build (m : ℕ) : ∀ v ∈ D, r v = m → ∀ T : List A, T.Nodup → S ⊆ T → T ⊆ D →
      ∃ (U : List A) (j : ℕ), P T v U j (j+1) ∧ U.Nodup ∧ S ⊆ U ∧ U ⊆ D ∧
        U.length = T.length + j ∧ ∀ w ∈ U, w ∈ T ∨ r w ≤ r v := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro v hv rank T ht hst htd
      by_cases present : v ∈ T
      · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp present
        obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hi
        exact ⟨T, 0, ref T i v (Nat.lt_of_lt_of_le lt (ht.length_le_of_subset htd)) hi,
          ht, hst, htd, rfl, fun _ hw => Or.inl hw⟩
      rcases gates v hv with old | ⟨b, x, y, hx, hy, rx, ry, H⟩
      · exact (present (hst old)).elim
      obtain ⟨U, a, px, hu, hsu, hud, lu, ux⟩ :=
        ih (r x) (by omega) x hx rfl T ht hst htd
      obtain ⟨V, c, py, hvn, hsv, hvd, lv, vy⟩ :=
        ih (r y) (by omega) y hy rfl U hu hsu hud
      have fresh : v ∉ V := by
        intro hin
        rcases vy v hin with h | h
        · exact (ux v h).elim present (Nat.not_le.mpr rx)
        · exact (Nat.not_le.mpr ry) h
      have combined := step T U V x y b a c px py
      rw [H] at combined
      refine ⟨v :: V, a+c+1, combined, List.nodup_cons.mpr ⟨fresh, hvn⟩,
        List.subset_cons_of_subset _ hsv, ?_, ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with h | h
        · exact h.symm ▸ hv
        · exact hvd h
      · rw [List.length_cons, lv, lu]
        omega
      · intro w hw
        rcases List.mem_cons.mp hw with h | h
        · exact Or.inr (Nat.le_of_eq (congrArg r h))
        rcases vy w h with hy' | hy'
        · exact (ux w hy').imp_right (fun hle => Nat.le_trans hle (Nat.le_of_lt rx))
        · exact Or.inr (Nat.le_trans hy' (Nat.le_of_lt ry))
  intro v hv
  obtain ⟨U, j, pr, hu, _, hud, size, _⟩ := build (r v) v hv rfl S hnod (fun _ h => h) hsub
  exact ⟨U, j, size ▸ hu.length_le_of_subset hud, pr⟩

