import Mathlib

/- Independent local extension of 90a68c8441bf, formalized with Codex.
For any n ≥ 2, the safe omissions are exactly the forests of checks.
One vertex is a band, one is a stack, and one more is common to both
sides. A skipped box joins a band to a stack. A skipped row or column
joins its group to the common vertex. Parallel edges at the common
vertex are ruled out explicitly by the two uniqueness hypotheses. -/

namespace OmissionForest
open SimpleGraph
set_option maxHeartbeats 800000

section Graph
variable {V : Type} [Fintype V] {G : SimpleGraph V}

-- An acyclic graph with an edge has a leaf different from any specified root.
theorem leaf_away (root : V) (acyc : G.IsAcyclic) (edge : ∃ x y, G.Adj x y) :
    ∃ v, v ≠ root ∧ ∃! w, G.Adj v w := by
  classical
  have : Nonempty V := ⟨root⟩
  obtain ⟨x,y,hxy⟩ := edge
  obtain ⟨u,v,p,hp,hmax⟩ := SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length G
  have hnil : ¬p.Nil := by
    have le := hmax _ _ hxy.toWalk hxy.isPath_toWalk
    intro h
    cases h
    simp at le
  by_cases h : u = root
  · refine ⟨v,fun hv => (hp.nil_iff_eq.not.mp hnil) (h.trans hv.symm),p.penultimate,?_,?_⟩
    · exact (p.adj_penultimate hnil).symm
    · intro a ha
      apply acyc.eq_penultimate_of_adj_end hp ha
      by_contra hx
      have hle := hmax _ _ _ (hp.concat hx ha)
      simp at hle
  · refine ⟨u,h,p.snd,p.adj_snd hnil,?_⟩
    intro a ha
    apply acyc.eq_snd_of_adj_start hp ha
    by_contra hx
    have hle := hmax _ _ _ (hp.cons hx (h := ha.symm))
    simp at hle

structure Oriented (G : SimpleGraph V) where
  link : V → V → Prop
  exists_link : ∃ x y, link x y
  supported : ∀ {x y}, link x y → G.Adj x y
  no_back : ∀ {x y}, link x y → ¬link y x
  next_unique : ∀ {x y z}, link x y → link x z → y = z
  prev_unique : ∀ {x y z}, link y x → link z x → y = z
  follows : ∀ {x y}, link x y → ∃ z, link y z
  precedes : ∀ {x y}, link x y → ∃ z, link z x

-- Orient a single cycle consistently. There is only one incoming and
-- one outgoing edge at each of its vertices.
omit [Fintype V] in
theorem orient (h : ¬G.IsAcyclic) : Nonempty (Oriented G) := by
  obtain ⟨v,w,hw⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp h
  have hlen : 2 < w.length := hw.three_le_length
  have : NeZero w.length := ⟨by omega⟩
  obtain ⟨f⟩ := (cycleGraph_isContained_iff hlen).mpr ⟨v,w,hw,rfl⟩
  let p : Fin w.length → V := f
  have pinj : Function.Injective p := f.injective
  have adj (i : Fin w.length) : G.Adj (p i) (p (i+1)) := by
    apply f.toHom.map_rel'
    rw [cycleGraph_adj']
    right
    rw [add_sub_cancel_left]
    simp [Nat.mod_eq_of_lt (by omega : 1 < w.length)]
  have nop (i : Fin w.length) : i+1+1 ≠ i := by
    intro he
    have con : (1 : Fin w.length) + 1 = 0 := by
      apply add_left_cancel (a := i)
      simpa only [← add_assoc,add_zero] using he
    have n1 : (1 : Fin w.length).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < w.length)]
    have hval := Fin.val_add_eq_of_add_lt (a := (1 : Fin w.length)) (b := 1) (by omega)
    rw [con] at hval
    simp only [Fin.val_zero] at hval
    omega
  let L (a b : V) := ∃ i, p i = a ∧ p (i+1) = b
  refine ⟨⟨L,⟨_,_,0,rfl,rfl⟩,?_,?_,?_,?_,?_,?_⟩⟩
  · rintro _ _ ⟨i,rfl,rfl⟩
    exact adj i
  · rintro _ _ ⟨i,rfl,rfl⟩ ⟨j,hj,hi⟩
    have := pinj hj
    subst j
    exact nop i (pinj hi)
  · rintro _ _ _ ⟨i,rfl,rfl⟩ ⟨j,hj,rfl⟩
    rw [pinj hj]
  · rintro _ _ _ ⟨i,rfl,rfl⟩ ⟨j,rfl,hj⟩
    rw [add_right_cancel (pinj hj)]
  · rintro _ _ ⟨i,rfl,rfl⟩
    exact ⟨_,i+1,rfl,rfl⟩
  · rintro _ _ ⟨i,rfl,rfl⟩
    exact ⟨_,i-1,rfl,by rw [sub_add_cancel]⟩
end Graph


-- Count each value once in every source group. Its target-group index
-- is then a permutation as soon as every other target group is complete.
theorem transfer {n : ℕ} (g : Fin n → Fin n → Fin n → Fin (n*n))
    (key : Fin n)
    (rows : ∀ i, Function.Injective (fun p : Fin n × Fin n => g i p.1 p.2))
    (cols : ∀ j, j ≠ key → Function.Injective (fun p : Fin n × Fin n => g p.1 j p.2)) :
    Function.Injective (fun p : Fin n × Fin n => g p.1 key p.2) := by
  classical
  have onto (F : Fin n × Fin n → Fin (n*n)) (hF : Function.Injective F) :
      Function.Surjective F := by
    exact ((Fintype.bijective_iff_injective_and_card F).2 ⟨hF,by simp⟩).2
  rintro ⟨a,b⟩ ⟨c,d⟩ eq
  change g a key b = g c key d at eq
  let y := g a key b
  have locate (i : Fin n) : ∃ p : Fin n × Fin n, g i p.1 p.2 = y :=
    onto _ (rows i) y
  choose pos hp using locate
  have unique (i j k : Fin n) (h : g i j k = y) : pos i = (j,k) :=
    rows i ((hp i).trans h.symm)
  have ha := unique a key b rfl
  have hc := unique c key d eq.symm
  have surj : Function.Surjective (fun i => (pos i).1) := by
    intro j
    by_cases hj : j = key
    · exact ⟨a,by simp [ha,hj]⟩
    obtain ⟨⟨i,k⟩,he⟩ := onto _ (cols j hj) y
    exact ⟨i,congrArg Prod.fst (unique i j k he)⟩
  have ac := (Finite.injective_iff_surjective.mpr surj) (show (pos a).1 = (pos c).1 from by rw [ha,hc])
  subst c
  rw [ha] at hc
  have hbd : b = d := congrArg (fun x : Fin n × Fin n => x.2) hc
  rw [hbd]

variable {n : ℕ}
abbrev Cell := Fin n × Fin n
abbrev Grid (n : ℕ) := Fin n → Fin n → Fin n → Fin n → Fin (n*n)
abbrev Mask (n : ℕ) := Fin n → Fin n → Prop
abbrev Node (n : ℕ) := Option (Fin n ⊕ Fin n)
abbrev band (i : Fin n) : Node n := some (.inl i)
abbrev stack (j : Fin n) : Node n := some (.inr j)

def row (g : Grid n) (i a : Fin n) : (Fin n × Fin n) → Fin (n*n) := fun p => g i a p.1 p.2
def col (g : Grid n) (j b : Fin n) : (Fin n × Fin n) → Fin (n*n) := fun p => g p.1 p.2 j b
def box (g : Grid n) (j i : Fin n) : (Fin n × Fin n) → Fin (n*n) := fun p => g i p.1 j p.2
def Rows (g : Grid n) (i a : Fin n) := Function.Injective (row g i a)
def Cols (g : Grid n) (j b : Fin n) := Function.Injective (col g j b)
def Boxes (g : Grid n) (j i : Fin n) := Function.Injective (box g j i)

def Pass (R C D : Mask n) (g : Grid n) :=
  (∀ i a, ¬ R i a → Rows g i a) ∧ (∀ j b, ¬ C j b → Cols g j b) ∧
    ∀ j i, ¬ D j i → Boxes g j i
def Valid (g : Grid n) :=
  (∀ i a, Rows g i a) ∧ (∀ j b, Cols g j b) ∧ ∀ j i, Boxes g j i
def Sound (R C D : Mask n) := ∀ g : Grid n, Pass R C D g → Valid g
def Unique (R : Mask n) := ∀ i a b, R i a → R i b → a = b

def edge (R C D : Mask n) : Node n → Node n → Prop
  | none, some (.inl i) | some (.inl i), none => ∃ a, R i a
  | none, some (.inr j) | some (.inr j), none => ∃ b, C j b
  | some (.inl i), some (.inr j) | some (.inr j), some (.inl i) => D j i
  | _, _ => False

def graph (R C D : Mask n) : SimpleGraph (Node n) where
  Adj := edge R C D
  symm := ⟨by rintro (_|(_|_)) (_|(_|_)) <;> exact id⟩
  loopless := ⟨by rintro (_|(_|_)) <;> exact id⟩

theorem graph_mono {R C D R' C' D' : Mask n}
    (r : ∀ i a, R i a → R' i a) (c : ∀ j b, C j b → C' j b)
    (d : ∀ j i, D j i → D' j i) : graph R C D ≤ graph R' C' D' := by
  rintro (_|(i|j)) (_|(a|b)) <;> simp only [graph,edge] <;> first
    | exact fun ⟨a,h⟩ => ⟨a,r _ _ h⟩
    | exact fun ⟨b,h⟩ => ⟨b,c _ _ h⟩
    | exact d _ _
    | tauto

theorem forest_suffices (R C D : Mask n) (ur : Unique R) (uc : Unique C)
    (h : (graph R C D).IsAcyclic) : Sound R C D := by
  classical
  rintro g ⟨rows,cols,boxes⟩
  let r : Mask n := fun i a => ¬ Rows g i a
  let c : Mask n := fun j b => ¬ Cols g j b
  let d : Mask n := fun j i => ¬ Boxes g j i
  have subR (i a) : r i a → R i a := fun bad => Classical.byContradiction fun hn => bad (rows _ _ hn)
  have subC (j b) : c j b → C j b := fun bad => Classical.byContradiction fun hn => bad (cols _ _ hn)
  have subD (j i) : d j i → D j i := fun bad => Classical.byContradiction fun hn => bad (boxes _ _ hn)
  let G := graph r c d
  have ac : G.IsAcyclic := h.anti (graph_mono subR subC subD)
  have noEdge : ¬ ∃ x y, G.Adj x y := by
    intro hE
    obtain ⟨v,hv,w,hw,one⟩ := leaf_away none ac hE
    rcases v with _ | (i|j)
    · exact hv rfl
    · rcases w with _ | (i'|j)
      · obtain ⟨a,ha⟩ : ∃ a, r i a := hw
        apply ha
        apply transfer (fun j a b => g i a j b) a
        · intro j
          by_contra bad
          exact Option.some_ne_none _ (one (stack j) bad)
        · intro b hba
          exact rows i b (fun h => hba (ur i b a h (subR _ _ ha)))
      · exact (show False from hw).elim
      · apply (show ¬ Boxes g j i from hw)
        apply transfer (fun a j b => g i a j b) j
        · intro a
          by_contra bad
          exact Option.some_ne_none _ (one none (show ∃ a, r i a from ⟨a,bad⟩)).symm
        · intro l hl
          by_contra bad
          have hj := one (stack l) bad
          exact hl (by simpa [stack] using hj)
    · rcases w with _ | (i|j')
      · obtain ⟨b,hb⟩ : ∃ b, c j b := hw
        apply hb
        apply transfer (fun i b a => g i a j b) b
        · intro i
          have good : Boxes g j i := by
            by_contra bad
            exact Option.some_ne_none _ (one (band i) bad)
          exact good.comp (Equiv.prodComm _ _).injective
        · intro x hxb
          exact cols j x (fun h => hxb (uc j x b h (subC _ _ hb)))
      · apply (show ¬ Boxes g j i from hw)
        have ok (b : Fin n) : Cols g j b := by
          by_contra bad
          exact Option.some_ne_none _ (one none (show ∃ b, c j b from ⟨b,bad⟩)).symm
        have ok' (l : Fin n) (hne : l ≠ i) : Boxes g j l := by
          by_contra bad
          exact hne (by simpa [band] using one (band l) bad)
        have aux := transfer (fun b l a => g l a j b) i ok
          (fun l hl => (ok' l hl).comp (Equiv.prodComm _ _).injective)
        exact aux.comp (Equiv.prodComm _ _).injective
      · exact (show False from hw).elim
  exact ⟨fun i a => Classical.byContradiction fun hn => noEdge ⟨band i,none,show ∃ x, r i x from ⟨a,hn⟩⟩,
    fun j b => Classical.byContradiction fun hn => noEdge ⟨stack j,none,show ∃ x, c j x from ⟨b,hn⟩⟩,
    fun j i => Classical.byContradiction fun hn => noEdge ⟨band i,stack j,hn⟩⟩

section Construction
variable [NeZero n]
abbrev Label (n : ℕ) := Fin (n*n)
abbrev Orders (n : ℕ) := Fin n → Equiv.Perm (Fin n)

-- Relabel stacks independently in each band, and bands independently
-- in each stack. Every such choice gives a full board.
def standard (r c : Fin n → Fin n) (U V : Orders n) : Grid n :=
  fun i a j b => finProdFinEquiv (a - r i + U i j, b - c j + V j i)

theorem standard_valid (r c : Fin n → Fin n) (U V : Orders n) :
    Valid (standard r c U V) := by
  refine ⟨?_,?_,?_⟩
  · rintro i a ⟨j,b⟩ ⟨k,d⟩ h
    obtain ⟨hj,hb⟩ := Prod.mk.inj (finProdFinEquiv.injective h)
    change a - r i + U i j = a - r i + U i k at hj
    have eq := (U i).injective (add_left_cancel hj)
    subst k
    change b - c j + V j i = d - c j + V j i at hb
    simp only [add_left_inj,sub_left_inj] at hb
    rw [hb]
  · rintro j b ⟨i,a⟩ ⟨k,d⟩ h
    obtain ⟨ha,hi⟩ := Prod.mk.inj (finProdFinEquiv.injective h)
    change b - c j + V j i = b - c j + V j k at hi
    have eq := (V j).injective (add_left_cancel hi)
    subst k
    change a - r i + U i j = d - r i + U i j at ha
    simp only [add_left_inj,sub_left_inj] at ha
    rw [ha]
  · rintro j i ⟨a,b⟩ ⟨c',d⟩ h
    obtain ⟨ha,hb⟩ := Prod.mk.inj (finProdFinEquiv.injective h)
    change a - r i + U i j = c' - r i + U i j at ha
    change b - c j + V j i = d - c j + V j i at hb
    simp only [add_left_inj,sub_left_inj] at ha hb
    rw [ha,hb]

-- A change at exactly one position breaks bijectivity.
omit [NeZero n] in
theorem break_one {f g : (Fin n × Fin n) → Label n} (p : Fin n × Fin n)
    (hf : Function.Injective f) (hne : g p ≠ f p)
    (hs : ∀ q, q ≠ p → g q = f q) : ¬ Function.Injective g := by
  intro hg
  have hsurj := ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf,by simp [Label]⟩).2
  obtain ⟨q,hq⟩ := hsurj (g p)
  have he : q ≠ p := fun e => hne (e ▸ hq.symm)
  exact he (hg ((hs q he).trans hq))

-- If two row checks in a band are both omitted, swap two entries in
-- one column of that band. Every box and column stays valid.
theorem unique_rows (R C D : Mask n) (h : Sound R C D) : Unique R := by
  intro i a b ra rb
  by_contra hab
  let f : Grid n := standard (fun _ => 0) (fun _ => 0) (fun _ => Equiv.refl _) (fun _ => Equiv.refl _)
  have hv : Valid f := standard_valid _ _ _ _
  let π : Fin n → Fin n → Fin n → Equiv.Perm (Fin n) := fun l j d =>
    if l = i ∧ j = 0 ∧ d = 0 then Equiv.swap a b else Equiv.refl _
  let g : Grid n := fun l x j d => f l (π l j d x) j d
  have pg : Pass R C D g := by
    refine ⟨?_,?_,?_⟩
    · intro l x keep
      have he : row g l x = row f l x := by
        funext p
        change f l (π l p.1 p.2 x) p.1 p.2 = _
        unfold π
        split
        · rename_i he
          have hxa : x ≠ a := fun hx => keep (by rw [he.1,hx];exact ra)
          have hxb : x ≠ b := fun hx => keep (by rw [he.1,hx];exact rb)
          rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
          rfl
        · rfl
      unfold Rows; rw [he]; exact hv.1 l x
    · rintro j d _ ⟨l,x⟩ ⟨l',x'⟩ he
      have eq : (l,π l j d x) = (l',π l' j d x') := hv.2.1 j d he
      obtain ⟨h1,h2⟩ := Prod.mk.inj eq
      subst l'
      rw [(π l j d).injective h2]
    · rintro j l _ ⟨x,d⟩ ⟨x',d'⟩ he
      have eq : (π l j d x,d) = (π l j d' x',d') := hv.2.2 j l he
      obtain ⟨h1,h2⟩ := Prod.mk.inj eq
      subst d'
      rw [(π l j d).injective h1]
  have bad : ¬Rows g i a := by
    apply break_one (0,0) (hv.1 i a)
    · change f i (π i 0 0 a) 0 0 ≠ f i a 0 0
      have eq : π i 0 0 a = b := by simp [π]
      rw [eq]
      intro hc
      exact hab (congrArg Prod.snd (show (i,a) = (i,b) from hv.2.1 0 0 hc.symm))
    · rintro ⟨j,d⟩ ne
      have hi : ¬(i = i ∧ j = 0 ∧ d = 0) := by simpa using ne
      change f i (π i j d a) j d = _
      unfold π
      rw [ite_eq_right hi]
      rfl
  exact bad ((h g pg).1 i a)

def transpose (g : Grid n) : Grid n := fun i a j b => g j b i a

theorem unique_cols (R C D : Mask n) (h : Sound R C D) : Unique C := by
  apply unique_rows C R (fun j i => D i j)
  rintro g ⟨ha,hb,hc⟩
  have h' : Pass R C D (transpose g) := by
    refine ⟨hb,ha,?_⟩
    intro j i he
    exact (hc i j he).comp (Equiv.prodComm _ _).injective
  obtain ⟨xr,xc,xb⟩ := h _ h'
  exact ⟨xc,xr,fun j i => (xb i j).comp (Equiv.prodComm _ _).injective⟩
end Construction

section Assignment
variable {X Y : Type}

-- A permutation can realize two disjoint one-point prescriptions.
theorem prescribe [DecidableEq X] (a b : X) (hne : a ≠ b)
    (P Q : X → Prop)
    (hp : ∀ x y, P x → P y → x = y)
    (hq : ∀ x y, Q x → Q y → x = y)
    (apart : ∀ x, P x → ¬ Q x) :
    ∃ e : Equiv.Perm X, (∀ x, P x → e x = a) ∧ ∀ x, Q x → e x = b := by
  classical
  have first : ∃ e : Equiv.Perm X, ∀ x, P x → e x = a := by
    by_cases h : ∃ x, P x
    · obtain ⟨i,hi⟩ := h
      exact ⟨Equiv.swap i a,fun x hx => by rw [hp x i hx hi, Equiv.swap_apply_left]⟩
    exact ⟨Equiv.refl _,fun x hx => (h ⟨x,hx⟩).elim⟩
  obtain ⟨e,he⟩ := first
  by_cases h : ∃ y, Q y
  · obtain ⟨j,hj⟩ := h
    refine ⟨e.trans (Equiv.swap (e j) b),?_,?_⟩
    · intro i hi
      have hij : i ≠ j := by intro eq; subst i; exact apart j hi hj
      change Equiv.swap (e j) b (e i) = a
      rw [Equiv.swap_apply_of_ne_of_ne (e.injective.ne hij) (by rw [he i hi];exact hne),he i hi]
    · intro i hi
      change Equiv.swap (e j) b (e i) = b
      rw [hq i j hi hj,Equiv.swap_apply_left]
  exact ⟨e,he,fun y hy => (h ⟨y,hy⟩).elim⟩

-- If both affected labels occur among the selected cells, the selective
-- transposition is indistinguishable from a global relabeling.
theorem swap_selected [DecidableEq Y] (a b : Y) (f : X → Y) (hf : Function.Injective f)
    (S : X → Prop) [DecidablePred S]
    (both : (∃ x, S x) → (∃ x, S x ∧ f x = a) ∧ (∃ y, S y ∧ f y = b)) :
    Function.Injective (fun x => if S x then Equiv.swap a b (f x) else f x) := by
  classical
  by_cases h : ∃ x, S x
  · obtain ⟨⟨x,hx,ha⟩,⟨y,hy,hb⟩⟩ := both h
    have same : (fun z => if S z then Equiv.swap a b (f z) else f z) =
        (Equiv.swap a b) ∘ f := by
      funext z
      simp only [Function.comp_apply]
      split
      · rfl
      · rename_i hz
        have h1 : f z ≠ a := fun hza => hz ((hf (hza.trans ha.symm)).symm ▸ hx)
        have h2 : f z ≠ b := fun hzb => hz ((hf (hzb.trans hb.symm)).symm ▸ hy)
        exact (Equiv.swap_apply_of_ne_of_ne h1 h2).symm
    rw [same]
    exact (Equiv.swap a b).injective.comp hf
  · push Not at h
    simpa only [h, ↓reduceIte] using hf

-- Every directed cycle has an edge not incident with the root.
theorem internal {V : Type} {G : SimpleGraph V} (O : Oriented G) (root : V) :
    ∃ a b, a ≠ root ∧ b ≠ root ∧ O.link a b := by
  obtain ⟨x,y,h⟩ := O.exists_link
  by_cases hx : x = root
  · subst x
    obtain ⟨z,hz⟩ := O.follows h
    exact ⟨y,z,(O.supported h).ne.symm,fun e => O.no_back h (e ▸ hz),hz⟩
  by_cases hy : y = root
  · subst y
    obtain ⟨z,hz⟩ := O.precedes h
    exact ⟨z,x,fun e => O.no_back h (e ▸ hz),hx,hz⟩
  exact ⟨x,y,hx,hy,h⟩
end Assignment

section Cycle
variable {R C D : Mask n} (O : Oriented (graph R C D))
def pos (i j : Fin n) := O.link (band i) (stack j)
def neg (i j : Fin n) := O.link (stack j) (band i)
def used (i j : Fin n) := pos O i j ∨ neg O i j

theorem box_edge : ∃ i j, used O i j := by
  obtain ⟨x,y,hx,hy,hxy⟩ := internal O none
  rcases x with _ | (i|j)
  · exact (hx rfl).elim
  · rcases y with _ | (k|l)
    · exact (hy rfl).elim
    · exact (show False from O.supported hxy).elim
    · exact ⟨i,l,.inl hxy⟩
  · rcases y with _ | (k|l)
    · exact (hy rfl).elim
    · exact ⟨k,j,.inr hxy⟩
    · exact (show False from O.supported hxy).elim

theorem used_box {i j : Fin n} (hu : used O i j) : D j i := by
  rcases hu with h|h
  · exact O.supported h
  · exact O.supported h

theorem band_pair (i : Fin n) (hn : ¬ ∃ a, R i a) :
    (∃ j, pos O i j) ↔ ∃ j, neg O i j := by
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨x,hx⟩ := O.precedes hj
    rcases x with _ | (k|l)
    · exact (hn (O.supported hx)).elim
    · exact (show False from O.supported hx).elim
    · exact ⟨l,hx⟩
  · rintro ⟨j,hj⟩
    obtain ⟨x,hx⟩ := O.follows hj
    rcases x with _ | (k|l)
    · exact (hn (O.supported hx)).elim
    · exact (show False from O.supported hx).elim
    · exact ⟨l,hx⟩

theorem stack_pair (j : Fin n) (hn : ¬ ∃ b, C j b) :
    (∃ i, pos O i j) ↔ ∃ i, neg O i j := by
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨x,hx⟩ := O.follows hi
    rcases x with _ | (k|l)
    · exact (hn (O.supported hx)).elim
    · exact ⟨k,hx⟩
    · exact (show False from O.supported hx).elim
  · rintro ⟨i,hi⟩
    obtain ⟨x,hx⟩ := O.precedes hi
    rcases x with _ | (k|l)
    · exact (hn (O.supported hx)).elim
    · exact ⟨k,hx⟩
    · exact (show False from O.supported hx).elim

theorem perm_band (a b : Fin n) (hne : a ≠ b) (i : Fin n) :
    ∃ e : Equiv.Perm (Fin n), (∀ j, pos O i j → e j = a) ∧ ∀ j, neg O i j → e j = b := by
  apply prescribe a b hne
  · exact fun j l h h' => by simpa [stack] using O.next_unique h h'
  · exact fun j l h h' => by simpa [stack] using O.prev_unique h h'
  · exact fun _ h => O.no_back h

theorem perm_stack (a b : Fin n) (hne : a ≠ b) (j : Fin n) :
    ∃ e : Equiv.Perm (Fin n), (∀ i, pos O i j → e i = a) ∧ ∀ i, neg O i j → e i = b := by
  apply prescribe a b hne
  · exact fun i l h h' => by simpa [band] using O.prev_unique h h'
  · exact fun i l h h' => by simpa [band] using O.next_unique h h'
  · exact fun _ h => O.no_back h
end Cycle

-- A cycle gives a counterexample. For each band choose the skipped
-- row when it exists. Do the same for columns. For every box on the
-- cycle, flip one entry, using the two labels assigned to the two
-- orientations. Every checked row and column sees either no change
-- or a transposition of two symbols.
theorem cycle_obstructs {R C D : Mask n} (hn : 2 ≤ n)
    (O : Oriented (graph R C D)) : ¬ Sound R C D := by
  classical
  have : NeZero n := ⟨by omega⟩
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have ab : a ≠ b := by
    intro e
    have := congrArg Fin.val e
    change 0 = 1 at this
    omega
  have chooseIndex (H : Mask n) (i : Fin n) : ∃ j, (∃ k, H i k) → H i j := by
    by_cases ex : ∃ k, H i k
    · exact ⟨ex.choose,fun _ => ex.choose_spec⟩
    · exact ⟨a,fun hx => (ex hx).elim⟩
  choose r hr using chooseIndex R
  choose c hc using chooseIndex C
  choose U hu hv using perm_band O a b ab
  choose V hs ht using perm_stack O a b ab
  let f := standard r c U V
  have hf : Valid f := standard_valid _ _ _ _
  let x : Label n := finProdFinEquiv (a,a)
  let y : Label n := finProdFinEquiv (b,b)
  have ne : x ≠ y := by
    intro he
    exact ab (Prod.mk.inj (finProdFinEquiv.injective he)).1
  have plus (i j) (h : pos O i j) : f i (r i) j (c j) = x := by
    simp [f,standard,x,hu i j h,hs j i h]
  have minus (i j) (h : neg O i j) : f i (r i) j (c j) = y := by
    simp [f,standard,y,hv i j h,ht j i h]
  let hit := fun (i l j k : Fin n) => l = r i ∧ k = c j ∧ used O i j
  let g : Grid n := fun i l j k => if hit i l j k then
    Equiv.swap x y (f i l j k) else f i l j k
  have pg : Pass R C D g := by
    refine ⟨?_,?_,?_⟩
    · intro i l hl
      apply swap_selected x y (row f i l) (hf.1 i l) (fun p => hit i l p.1 p.2)
      rintro ⟨⟨j,k⟩,he,_,use⟩
      have hn' : ¬∃ l, R i l := fun hh => hl (he.symm ▸ hr i hh)
      have eq := band_pair O i hn'
      obtain ⟨⟨j₀,h₀⟩,⟨j₁,h₁⟩⟩ :
          (∃ t, pos O i t) ∧ (∃ t, neg O i t) := by
        rcases use with p|q
        · exact ⟨⟨j,p⟩,eq.mp ⟨j,p⟩⟩
        · exact ⟨eq.mpr ⟨j,q⟩,⟨j,q⟩⟩
      subst l
      exact ⟨⟨(j₀,c j₀),⟨rfl,rfl,.inl h₀⟩,plus i j₀ h₀⟩,
        ⟨(j₁,c j₁),⟨rfl,rfl,.inr h₁⟩,minus i j₁ h₁⟩⟩
    · intro j k hk
      apply swap_selected x y (col f j k) (hf.2.1 j k) (fun p => hit p.1 p.2 j k)
      rintro ⟨⟨i,l⟩,_,he,use⟩
      have hn' : ¬∃ k, C j k := fun hh => hk (he.symm ▸ hc j hh)
      have eq := stack_pair O j hn'
      obtain ⟨⟨i₀,h₀⟩,⟨i₁,h₁⟩⟩ :
          (∃ t, pos O t j) ∧ (∃ t, neg O t j) := by
        rcases use with p|q
        · exact ⟨⟨i,p⟩,eq.mp ⟨i,p⟩⟩
        · exact ⟨eq.mpr ⟨i,q⟩,⟨i,q⟩⟩
      subst k
      exact ⟨⟨(i₀,r i₀),⟨rfl,rfl,.inl h₀⟩,plus i₀ j h₀⟩,
        ⟨(i₁,r i₁),⟨rfl,rfl,.inr h₁⟩,minus i₁ j h₁⟩⟩
    · intro j i hd
      have hh : ¬ used O i j := fun hu => hd (used_box O hu)
      have he : box g j i = box f j i := by
        funext z
        simp [box,g,hit,hh]
      unfold Boxes
      rw [he]
      exact hf.2.2 j i
  obtain ⟨i,j,hij⟩ := box_edge O
  have broken : ¬ Boxes g j i := by
    apply break_one (r i,c j) (hf.2.2 j i)
    · change g i (r i) j (c j) ≠ f i (r i) j (c j)
      have here : hit i (r i) j (c j) := ⟨rfl,rfl,hij⟩
      unfold g
      rw [ite_eq_left here]
      rcases hij with h|h
      · rw [plus i j h,Equiv.swap_apply_left]
        exact ne.symm
      · rw [minus i j h,Equiv.swap_apply_right]
        exact ne
    · rintro ⟨l,k⟩ neq
      have no : ¬hit i l j k := fun h => neq (Prod.ext h.1 h.2.1)
      exact ite_eq_right no
  exact fun sound => broken ((sound g pg).2.2 j i)

/-- Exact criterion for deleting row, column and box tests on a Sudoku
board. The two uniqueness clauses exclude parallel edges to the root. -/
theorem exact_criterion (hn : 2 ≤ n) (R C D : Mask n) :
    Sound R C D ↔ Unique R ∧ Unique C ∧ (graph R C D).IsAcyclic := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · intro sound
    refine ⟨unique_rows R C D sound, unique_cols R C D sound, ?_⟩
    by_contra h
    obtain ⟨O⟩ := orient h
    exact cycle_obstructs hn O sound
  · rintro ⟨hr,hc,h⟩
    exact forest_suffices R C D hr hc h

-- The dimension bound is sharp. Count the individual row, column and
-- box predicates, even when two omitted tests would give parallel edges.
abbrev Test (n : ℕ) :=
  (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n)
def skipped (R C D : Mask n) : Test n → Prop
  | .inl (i,a) => R i a
  | .inr (.inl (j,b)) => C j b
  | .inr (.inr (j,i)) => D j i

def ends : Test n → Sym2 (Node n)
  | .inl (i,_) => s(none, band i)
  | .inr (.inl (j,_)) => s(none, stack j)
  | .inr (.inr (j,i)) => s(band i,stack j)

open scoped Classical
noncomputable def dropped (R C D : Mask n) : Finset (Test n) := Finset.univ.filter (skipped R C D)

theorem edgeOfTest (R C D : Mask n) {t : Test n} (ht : skipped R C D t) :
    ends t ∈ (graph R C D).edgeSet := by
  rcases t with ⟨i,a⟩|⟨j,b⟩|⟨j,i⟩
  · exact (show ∃ a, R i a from ⟨a,ht⟩)
  · exact (show ∃ b, C j b from ⟨b,ht⟩)
  · exact (show D j i from ht)

theorem test_inj (R C D : Mask n) (hr : Unique R) (hc : Unique C) :
    ∀ t u, skipped R C D t → skipped R C D u → ends t = ends u → t = u := by
  rintro (⟨i,a⟩|⟨j,b⟩|⟨j,i⟩) (⟨l,z⟩|⟨k,y⟩|⟨k,l⟩) ht hu eq <;>
    simp only [ends,Sym2.eq_iff,band,stack,Option.some.injEq,Sum.inl.injEq,
      Sum.inr.injEq, skipped] at eq ht hu <;> simp at eq
  · subst l; rw [hr i a z ht hu]
  · subst k; rw [hc j b y ht hu]
  · obtain ⟨rfl,rfl⟩ := eq
    rfl

theorem upper (hn : 2 ≤ n) (R C D : Mask n) (hs : Sound R C D) :
    (dropped R C D).card ≤ 2*n := by
  classical
  obtain ⟨hr,hc,hf⟩ := (exact_criterion hn R C D).mp hs
  let T := dropped R C D
  have mem {t : Test n} (h : t ∈ T) : skipped R C D t := (Finset.mem_filter.mp h).2
  have hsub : (↑(T.image ends) : Set (Sym2 (Node n))) ⊆ (graph R C D).edgeSet := by
    intro e he
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp he
    exact edgeOfTest R C D (mem ht)
  have subcard := Set.ncard_le_ncard hsub
  have inj : Set.InjOn ends (↑T : Set (Test n)) :=
    fun x hx y hy => test_inj R C D hr hc x y (mem hx) (mem hy)
  rw [Set.ncard_coe_finset,Finset.card_image_of_injOn inj] at subcard
  have few := hf.ncard_edgeSet_add_one_le_card
  simp only [Nat.card_eq_fintype_card,Node,Fintype.card_option,Fintype.card_sum,Fintype.card_fin] at few
  change T.card ≤ 2*n
  omega

theorem attain (hn : 2 ≤ n) :
    ∃ R C D : Mask n, Sound R C D ∧ (dropped R C D).card = 2*n := by
  classical
  let z : Fin n := ⟨0,by omega⟩
  let M : Mask n := fun _ x => x = z
  let E : Mask n := fun _ _ => False
  have good : Sound M M E := by
    rintro g ⟨hr,hc,hb⟩
    have boxes : ∀ j i, Boxes g j i := fun j i => hb _ _ id
    refine ⟨?_,?_,boxes⟩
    · intro i a
      by_cases e : a = z
      · subst a
        exact transfer (fun j a b => g i a j b) z (fun j => boxes j i) (hr i)
      exact hr _ _ e
    · intro j b
      by_cases e : b = z
      · subst b
        exact transfer (fun i b a => g i a j b) z
          (fun i => (boxes j i).comp (Equiv.prodComm _ _).injective) (hc j)
      exact hc _ _ e
  refine ⟨M,M,E,good,le_antisymm (upper hn M M E good) ?_⟩
  let src : Fin n ⊕ Fin n → Test n := Sum.elim (fun i => .inl (i,z)) (fun j => .inr (.inl (j,z)))
  have inj : Function.Injective src := by rintro (i|j) (i'|j') <;> simp [src]
  have sub : Finset.univ.image src ⊆ dropped M M E := by
    intro t ht
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ht
    cases x <;> simp [dropped,skipped,src,M]
  have h := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at h
  simpa only [two_mul] using h
end OmissionForest
