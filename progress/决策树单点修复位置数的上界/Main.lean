import Mathlib

-- Formalized with Codex assistance.
-- A tree with at most n leaves omits a coordinate. A repair at x thus
-- gives an edge through x on which the repaired table is invariant.
namespace RepairCube
abbrev Point (n : ℕ) := Fin n → Bool
abbrev Table (n : ℕ) := Point n → Bool
variable {n : ℕ}
def step (x : Point n) (i : Fin n) : Point n :=
  fun a => if a = i then !(x a) else x a
def edit (f : Table n) (x : Point n) : Table n :=
  fun y => if y = x then !(f y) else f y
def Free (f : Table n) (i : Fin n) : Prop := ∀ x, f (step x i) = f x
def Small (s : ℕ) (f : Table n) : Prop :=
  ∀ R : Table n → ℕ → Prop, (∀ b, R (fun _ => b) 1) →
    (∀ (i : Fin n) g h u v, R g u → R h v →
      R (fun x => if x i then g x else h x) (u+v)) →
    ∃ l, l ≤ s ∧ R f l
def Edge (x : Point n) (i : Fin n) (a : Point n) : Prop := a = x ∨ a = step x i
def star (x : Point n) : Finset (Point n) := insert x (Finset.univ.image (step x))

theorem step_ne (x : Point n) (i : Fin n) : step x i ≠ x := by
  intro h
  have e := congrFun h i
  cases hx : x i <;> simp [step,hx] at e

@[simp] theorem step_twice (x : Point n) (i : Fin n) : step (step x i) i = x := by
  funext a
  by_cases h : a = i <;> simp [step,h]

theorem commute (x : Point n) (i j : Fin n) : step (step x i) j = step (step x j) i := by
  funext a
  unfold step
  split_ifs <;> rfl

theorem step_inj (x : Point n) : Function.Injective (step x) := by
  intro i j h
  by_contra hn
  have e := congrFun h i
  cases hx : x i <;> simp [step,hn,hx] at e

theorem star_card (x : Point n) : (star x).card = n+1 := by
  have h : x ∉ Finset.univ.image (step x) := by
    intro hx
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hx
    exact step_ne x i hi
  rw [star,Finset.card_insert_of_notMem h,Finset.card_image_of_injective _ (step_inj x)]
  simp

theorem sparse {s : ℕ} {f : Table n} (hf : Small s f) :
    ∃ D : Finset (Fin n), D.card < s ∧ ∀ i ∉ D, Free f i := by
  let R := fun (g : Table n) (l : ℕ) => ∃ D : Finset (Fin n), D.card < l ∧ ∀ i ∉ D, Free g i
  have leaf (b : Bool) : R (fun _ => b) 1 := ⟨∅,by simp,fun _ _ _ => rfl⟩
  have branch (i : Fin n) (g h : Table n) (u v : ℕ) (hg : R g u) (hh : R h v) :
      R (fun x => if x i then g x else h x) (u+v) := by
    obtain ⟨D,hD,hd⟩ := hg
    obtain ⟨E,hE,he⟩ := hh
    refine ⟨insert i (D ∪ E),?_,?_⟩
    · have a := Finset.card_insert_le i (D ∪ E)
      have b := Finset.card_union_le D E
      omega
    · intro j hj x
      simp only [Finset.mem_insert,Finset.mem_union,not_or] at hj
      have e : step x j i = x i := by simp [step,Ne.symm hj.1]
      simp only [e,hd j hj.2.1 x,he j hj.2.2 x]
  obtain ⟨l,hl,D,hD,hd⟩ := hf R leaf branch
  exact ⟨D,lt_of_lt_of_le hD hl,hd⟩

theorem free_coord {s : ℕ} {f : Table n} (hs : s ≤ n) (hf : Small s f) :
    ∃ i, Free f i := by
  obtain ⟨D,hD,h⟩ := sparse hf
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show D.card < (Finset.univ : Finset (Fin n)).card by simpa using hD.trans_le hs)
  exact ⟨i,h i hi⟩

theorem free_away {s : ℕ} {f : Table n} (hs : s < n) (hf : Small s f) (a : Fin n) :
    ∃ i, i ≠ a ∧ Free f i := by
  obtain ⟨D,hD,h⟩ := sparse hf
  have hm : (insert a D).card < (Finset.univ : Finset (Fin n)).card := by
    have := Finset.card_insert_le a D
    simp only [Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hm
  simp only [Finset.mem_insert,not_or] at hi
  exact ⟨i,hi.1,h i hi.2⟩

-- On the square with base x and directions i,j, a second exceptional
-- point must occur. This also covers a collapsed square when i = j.
theorem edges_meet {f : Table n} {x y : Point n} {i j : Fin n}
    (hx : Free (edit f x) i) (hy : Free (edit f y) j) :
    ∃ w, Edge x i w ∧ Edge y j w := by
  by_cases a : x = y
  · exact ⟨x,.inl rfl,.inl a⟩
  by_cases b : step x i = y
  · exact ⟨step x i,.inr rfl,.inl b⟩
  by_cases c : x = step y j
  · exact ⟨x,.inl rfl,.inr c⟩
  by_cases d : step x i = step y j
  · exact ⟨step x i,.inr rfl,.inr d⟩
  have e : step x j ≠ y := fun h => c (by rw [← h,step_twice])
  have h1 := hx x
  have h2 := hy x
  simp only [edit,ite_eq_right (step_ne x i)] at h1
  simp only [edit,ite_eq_right e,ite_eq_right a] at h2
  have eq : f (step x i) = f (step x j) := by
    by_cases he : i = j
    · rw [he]
    have hn : step (step x i) j ≠ x := by
      intro hh
      have h0 := congrArg (fun u => step u j) hh
      exact he (step_inj x (by simpa using h0))
    have hm : step (step x i) j ≠ y := fun h => d (by rw [← h,step_twice])
    have h3 := hx (step x j)
    have h4 := hy (step x i)
    rw [commute] at h3
    simp only [edit,ite_eq_right hn,ite_eq_right (step_ne x j)] at h3
    simp only [edit,ite_eq_right hm,ite_eq_right b] at h4
    exact h4.symm.trans h3
  have bad : (!f x) = f x := h1.symm.trans (eq.trans h2)
  cases hz : f x <;> simp [hz] at bad

theorem other_end {x a b : Point n} {i : Fin n}
    (ha : Edge x i a) (hb : Edge x i b) (hd : a ≠ b) : b = step a i := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp_all

theorem no_triangle (x : Point n) (i j k : Fin n) :
    step x k ≠ step (step x i) j := by
  intro h
  by_cases hki : k = i
  · subst k
    exact step_ne _ _ h.symm
  by_cases hkj : k = j
  · subst k
    rw [commute] at h
    exact step_ne _ _ h.symm
  have bad := congrFun h k
  cases hx : x k <;> simp [step,hki,hkj,hx] at bad

-- Pairwise intersecting edges of a triangle-free graph have a common vertex.
theorem center (S : Finset (Point n)) (hs : S.Nonempty)
    (d : Point n → Fin n)
    (pair : ∀ x ∈ S, ∀ y ∈ S, ∃ w, Edge x (d x) w ∧ Edge y (d y) w) :
    ∃ p, ∀ x ∈ S, Edge x (d x) p := by
  obtain ⟨x,hx⟩ := hs
  by_cases h : ∀ y ∈ S, Edge y (d y) x
  · exact ⟨x,h⟩
  push Not at h
  obtain ⟨y,hy,ny⟩ := h
  have hy' : Edge y (d y) (step x (d x)) := by
    obtain ⟨w,hw,hy'⟩ := pair x hx y hy
    rcases hw with rfl|rfl
    · contradiction
    · exact hy'
  refine ⟨step x (d x),?_⟩
  intro z hz
  by_contra nz
  have hz' : Edge z (d z) x := by
    obtain ⟨w,hw,hz'⟩ := pair x hx z hz
    rcases hw with rfl|rfl
    · exact hz'
    · contradiction
  obtain ⟨w,hw1,hw2⟩ := pair y hy z hz
  have p : x ≠ w := by intro e; subst w;contradiction
  have q : step x (d x) ≠ w := by intro e; subst w;contradiction
  exact no_triangle x (d x) (d y) (d z)
    ((other_end hz' hw2 p).symm.trans (other_end hy' hw1 q))

theorem fits_star {S : Finset (Point n)} {p : Point n} {d : Point n → Fin n}
    (h : ∀ x ∈ S, Edge x (d x) p) : S ⊆ star p := by
  intro x hx
  rcases h x hx with h|h
  · exact Finset.mem_insert.mpr (.inl h.symm)
  · apply Finset.mem_insert.mpr
    exact .inr (Finset.mem_image.mpr ⟨d x,Finset.mem_univ _,by rw [h,step_twice]⟩)

theorem common {f : Table n} {S : Finset (Point n)}
    (hn : 0 < n) (hs : S.Nonempty)
    (h : ∀ x ∈ S, Small n (edit f x)) :
    ∃ (p : Point n) (d : Point n → Fin n), (∀ x ∈ S, Edge x (d x) p) ∧
      ∀ x ∈ S, Free (edit f x) (d x) := by
  have g (x : Point n) : ∃ i, x ∈ S → Free (edit f x) i := by
    by_cases hx : x ∈ S
    · obtain ⟨i,hi⟩ := free_coord (le_refl n) (h x hx)
      exact ⟨i,fun _ => hi⟩
    · exact ⟨⟨0,hn⟩,fun h => (hx h).elim⟩
  choose d hd using g
  obtain ⟨p,hp⟩ := center S hs d (fun x hx y hy => edges_meet (hd x hx) (hd y hy))
  exact ⟨p,d,hp,hd⟩

theorem unique_small {s : ℕ} {f : Table n} {S : Finset (Point n)} (hs : s < n)
    (h : ∀ x ∈ S, Small s (edit f x)) : S.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  funext a
  obtain ⟨i,hi,hfi⟩ := free_away hs (h x hx) a
  obtain ⟨j,hj,hfj⟩ := free_away hs (h y hy) a
  obtain ⟨w,wx,wy⟩ := edges_meet hfi hfj
  have ea : w a = x a := by
    rcases wx with rfl|rfl
    · rfl
    · simp [step,Ne.symm hi]
  have eb : w a = y a := by
    rcases wy with rfl|rfl
    · rfl
    · simp [step,Ne.symm hj]
  exact ea.symm.trans eb

-- Flipping either end of an exceptional edge makes its two values agree.
theorem transfer {f : Table n} (p : Point n) (i : Fin n)
    (h : Free (edit f (step p i)) i) : Free (edit f p) i := by
  have eq : (! (f (step p i))) = f p := by
    simpa only [edit,ite_eq_right (step_ne p i).symm,↓reduceIte] using h p
  have rev : f (step p i) = !(f p) := by rw [← eq,Bool.not_not]
  intro x
  by_cases a : x = p
  · subst x
    simp [edit,step_ne,rev]
  by_cases b : x = step p i
  · subst x
    simp [edit,step_ne,rev]
  have c : step x i ≠ p := fun hx => b (by rw [← hx,step_twice])
  have d : step x i ≠ step p i := fun hx => a (by
    have z := congrArg (fun u => step u i) hx
    simpa using z)
  simpa only [edit,ite_eq_right a,ite_eq_right b,ite_eq_right c,ite_eq_right d] using h x

theorem constant {f : Table n} (p : Point n) (h : ∀ i, Free f i) :
    f = fun _ => f p := by
  have aux (D : Finset (Fin n)) :
      ∀ x : Point n, (∀ a ∉ D, x a = p a) → f x = f p := by
    induction D using Finset.induction_on with
    | empty =>
      intro x hx
      exact congrArg f (funext fun a => hx a (by simp))
    | @insert i D hi ih =>
      intro x hx
      have ha (a) (hai : a ≠ i) (ha : a ∉ D) : x a = p a :=
        hx a (by simp [hai,ha])
      by_cases e : x i = p i
      · apply ih
        intro a hD
        by_cases h' : a = i
        · rwa [h']
        exact ha a h' hD
      rw [← h i x]
      apply ih
      intro a hD
      by_cases h' : a = i
      · subst a
        cases h1 : x i <;> cases h2 : p i <;> simp [step,h1,h2] at e ⊢
      · simpa [step,h'] using ha a h' hD
  exact funext fun x => aux Finset.univ x (by simp)

theorem maximal {f : Table n} {S : Finset (Point n)} (hn : 0 < n)
    (hs : S.card = n+1) (h : ∀ x ∈ S, Small n (edit f x)) :
    ∃ (b : Bool) (p : Point n), f = edit (fun _ => b) p := by
  obtain ⟨p,d,hp,hd⟩ := common hn (Finset.card_pos.mp (by omega : S.card > 0)) h
  have he : S = star p := Finset.eq_of_subset_of_card_le (fits_star hp) (by rw [star_card,hs])
  have hall (i : Fin n) : Free (edit f p) i := by
    have hx : step p i ∈ S := by
      rw [he]
      exact Finset.mem_insert.mpr (.inr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
    have eqd : d (step p i) = i := by
      apply step_inj p
      have hy := (hp _ hx).resolve_left (step_ne p i).symm
      exact (congrArg (fun u => step u (d (step p i))) hy).trans (step_twice _ _)
    apply transfer
    simpa only [eqd] using hd _ hx
  refine ⟨edit f p p,p,?_⟩
  rw [← constant p hall]
  funext x
  by_cases he : x = p <;> simp [edit,he]

-- An indicator of a subcube with |D| fixed coordinates uses |D|+1 leaves.
def patch (b : Bool) (p : Point n) (D : Finset (Fin n)) : Table n :=
  fun y => if ∀ i ∈ D, y i = p i then !b else b

theorem box (b : Bool) (p : Point n) (D : Finset (Fin n)) :
    Small (D.card+1) (patch b p D) := by
  intro R leaf branch
  refine ⟨_,le_rfl,?_⟩
  induction D using Finset.induction_on with
  | empty =>
    have he : patch b p ∅ = fun _ => !b := by funext y; simp [patch]
    rw [he,Finset.card_empty]
    exact leaf (!b)
  | @insert i D hi ih =>
    rw [Finset.card_insert_of_notMem hi]
    cases e : p i
    · have he : patch b p (insert i D) =
          fun y => if y i then b else patch b p D y := by
        funext y
        cases h : y i <;> simp [patch,h,e]
      rw [he, Nat.add_comm (D.card+1) 1]
      exact branch i _ _ _ _ (leaf b) ih
    · have he : patch b p (insert i D) =
          fun y => if y i then patch b p D y else b := by
        funext y
        cases h : y i <;> simp [patch,h,e]
      rw [he]
      exact branch i _ _ _ _ ih (leaf b)

theorem repair_self (b : Bool) (p : Point n) {s : ℕ} (hs : 1 ≤ s) :
    Small s (edit (edit (fun _ => b) p) p) := by
  have h : edit (edit (fun _ => b) p) p = fun _ => b := by
    funext x
    by_cases hx : x = p <;> simp [edit,hx]
  rw [h]
  exact fun _ leaf _ => ⟨1,hs,leaf b⟩

theorem repair_next (b : Bool) (p : Point n) (i : Fin n) :
    Small n (edit (edit (fun _ => b) p) (step p i)) := by
  let D : Finset (Fin n) := Finset.univ.erase i
  have eq (y : Point n) : (∀ a ∈ D, y a = p a) ↔ (y = p ∨ y = step p i) := by
    constructor
    · intro ha
      by_cases h : y i = p i
      · left
        funext a
        by_cases e : a = i
        · rwa [e]
        exact ha a (by simp [D,e])
      · right
        funext a
        by_cases e : a = i
        · subst a
          cases h1 : y i <;> cases h2 : p i <;> simp [step,h1,h2] at h ⊢
        · rw [ha a (by simp [D,e])]
          simp [step,e]
    · rintro (rfl|rfl) a ha
      · rfl
      · simp [step,(Finset.mem_erase.mp ha).1]
  have he : edit (edit (fun _ => b) p) (step p i) = patch b p D := by
    funext y
    by_cases hy : y = p
    · subst y
      simp [edit,patch,(step_ne p i).symm]
    by_cases hi : y = step p i
    · simp only [edit,patch,eq,hi,step_ne,↓reduceIte,or_true]
    · simp [edit,patch,eq,hy,hi]
  have size : D.card + 1 = n :=
    (Finset.card_erase_add_one (Finset.mem_univ i)).trans (by simp)
  rw [he]
  have h := box b p D
  rw [size] at h
  exact h

theorem rejects (b : Bool) (p : Point n) {s : ℕ} (hs : s ≤ n) :
    ¬ Small s (edit (fun _ => b) p) := by
  intro h
  obtain ⟨i,h⟩ := free_coord hs h
  have eq := h p
  cases b <;> simp [edit,step_ne] at eq

theorem repair_all (b : Bool) (p : Point n) (hn : 0 < n) (x : Point n) (hx : x ∈ star p) :
    Small n (edit (edit (fun _ => b) p) x) := by
  rcases Finset.mem_insert.mp hx with e|h
  · subst x
    exact repair_self b p hn
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  exact repair_next b p i

end RepairCube

open RepairCube in
theorem OG.Sce51a777431b3a9e62979d909179c375 :
    ∀ n s : ℕ, 1 ≤ s → s ≤ n →
      let X := Fin n → Bool
      let T := X → Bool
      let flip := fun (f : T) (x : X) (y : X) => if y = x then !(f y) else f y
      let P := fun f : T =>
        ∀ R : T → ℕ → Prop, (∀ b, R (fun _ => b) 1) →
          (∀ (i : Fin n) g h u v, R g u → R h v →
            R (fun x => if x i then g x else h x) (u+v)) →
          ∃ l, l ≤ s ∧ R f l
      let m := if s = n then n+1 else 1
      (∀ f, ¬ P f → ∀ S : Finset X, (∀ x ∈ S, P (flip f x)) → S.card ≤ m) ∧
      ∃ f, ¬ P f ∧ ∃ S : Finset X, S.card = m ∧ ∀ x ∈ S, P (flip f x) := by
  intro n s hs hsn X T flip P m
  constructor
  · intro f _ S h
    change ∀ x ∈ S, Small s (edit f x) at h
    unfold m
    split
    · rename_i e
      subst s
      by_cases hz : S.Nonempty
      · obtain ⟨p,d,hp,_⟩ := common hs hz h
        exact (Finset.card_le_card (fits_star hp)).trans_eq (star_card p)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hz]
        simp
    · exact unique_small (by omega) h
  · let p : Point n := fun _ => false
    refine ⟨edit (fun _ => false) p,rejects false p hsn,?_⟩
    by_cases e : s = n
    · subst s
      exact ⟨star p,by simpa [m] using star_card p,repair_all false p hs⟩
    · refine ⟨{p},by simp [m,e],?_⟩
      intro y hy
      obtain rfl := Finset.mem_singleton.mp hy
      exact repair_self false _ hs
