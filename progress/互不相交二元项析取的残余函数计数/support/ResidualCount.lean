import Mathlib

-- A local refinement of the OpenGoat residual-family problem, with Codex.
-- Count the residuals for each particular cut, allowing d = 0 as well.
namespace R12.Residual
open scoped Classical
abbrev X := ℕ → Prop
abbrev Output := X → Prop

def formula (m d : ℕ) (x : X) : Prop :=
  (∃ j < m, x j ∧ x (m+d+j)) ∨ (∃ j, m ≤ j ∧ j < m+d ∧ x j)

def residual (m d : ℕ) (P x y : X) : Prop :=
  formula m d (fun j => if P j then x j else y j)

def Split (m d : ℕ) (P : X) := {i : Fin m //
  (P i ∧ ¬ P (m+d+i)) ∨ (¬ P i ∧ P (m+d+i))}

noncomputable instance (m d : ℕ) (P : X) : Fintype (Split m d P) := by
  unfold Split; infer_instance

def trigger (m d : ℕ) (P : X) : Prop :=
  (∃ j < m, P j ∧ P (m+d+j)) ∨ (∃ j, m ≤ j ∧ j < m+d ∧ P j)

variable {m d : ℕ} {P : X}

noncomputable def fixed (i : Split m d P) : ℕ :=
  if P i.val then i.val else m+d+i.val
noncomputable def free (i : Split m d P) : ℕ :=
  if P i.val then m+d+i.val else i.val

theorem endpoints (i : Split m d P) : P (fixed i) ∧ ¬ P (free i) := by
  rcases i.property with h|h
  · simp [fixed,free,h.1,h.2]
  · simp [fixed,free,h.1,h.2]

theorem fixed_inj : Function.Injective (@fixed m d P) := by
  intro i j h
  apply Subtype.ext
  apply Fin.ext
  unfold fixed at h
  split_ifs at h <;> omega

theorem free_inj : Function.Injective (@free m d P) := by
  intro i j h
  apply Subtype.ext
  apply Fin.ext
  unfold free at h
  split_ifs at h <;> omega

def idle (m d : ℕ) (P y : X) : Prop :=
  (∃ j < m, ¬ P j ∧ ¬ P (m+d+j) ∧ y j ∧ y (m+d+j)) ∨
  (∃ j, m ≤ j ∧ j < m+d ∧ ¬ P j ∧ y j)
def live (m d : ℕ) (P x : X) : Prop :=
  (∃ j < m, P j ∧ P (m+d+j) ∧ x j ∧ x (m+d+j)) ∨
  (∃ j, m ≤ j ∧ j < m+d ∧ P j ∧ x j)

def family (a : Split m d P → Bool) (y : X) : Prop :=
  idle m d P y ∨ ∃ i, a i = true ∧ y (free i)

noncomputable def read (m d : ℕ) (P x : X) (i : Split m d P) := decide (x (fixed i))

theorem decomp (m d : ℕ) (P x y : X) :
    residual m d P x y ↔ live m d P x ∨ family (read m d P x) y := by
  unfold residual formula live family idle
  simp only [read, decide_eq_true_iff]
  constructor
  · rintro (⟨j,hj,h1,h2⟩|⟨j,h0,hj,h⟩)
    · by_cases a : P j <;> by_cases b : P (m+d+j) <;>
        simp only [a,b,↓reduceIte] at h1 h2
      · exact .inl (.inl ⟨j,hj,a,b,h1,h2⟩)
      · right; right
        refine ⟨⟨⟨j,hj⟩,Or.inl ⟨a,b⟩⟩,?_⟩
        simpa [fixed,free,a] using And.intro h1 h2
      · right; right
        refine ⟨⟨⟨j,hj⟩,Or.inr ⟨a,b⟩⟩,?_⟩
        simpa [fixed,free,a] using And.intro h2 h1
      · exact .inr (.inl (.inl ⟨j,hj,a,b,h1,h2⟩))
    · by_cases a : P j
      · exact .inl (.inr ⟨j,h0,hj,a,by simpa [a] using h⟩)
      · exact .inr (.inl (.inr ⟨j,h0,hj,a,by simpa [a] using h⟩))
  · rintro ((⟨j,hj,a,b,h1,h2⟩ | ⟨j,h0,hj,a,h⟩) | (⟨j,hj,a,b,h1,h2⟩ | ⟨j,h0,hj,a,h⟩) | ⟨i,hx,hy⟩)
    · exact .inl ⟨j,hj,by simp [a,h1],by simp [b,h2]⟩
    · exact .inr ⟨j,h0,hj,by simp [a,h]⟩
    · exact .inl ⟨j,hj,by simp [a,h1],by simp [b,h2]⟩
    · exact .inr ⟨j,h0,hj,by simp [a,h]⟩
    · left
      refine ⟨i.val,i.val.isLt,?_⟩
      rcases i.property with ⟨h,g⟩|⟨h,g⟩ <;>
        simp only [fixed,free,h,g,↓reduceIte] at hx hy ⊢
      · exact ⟨hx,hy⟩
      · exact ⟨hy,hx⟩

theorem distinguish (a : Split m d P → Bool) (i : Split m d P) :
    family a (fun j => j = free i) ↔ a i = true := by
  constructor
  · rintro ((⟨j,hj,_,_,h,g⟩|⟨j,hj,h',_,h⟩)|⟨k,h,e⟩)
    · omega
    · unfold free at h
      split_ifs at h <;> omega
    · exact (free_inj e) ▸ h
  · exact fun h => .inr ⟨i,h,rfl⟩

theorem inj : Function.Injective (@family m d P) := by
  intro a b h
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [← distinguish a i,← distinguish b i,h]

theorem realize (a : Split m d P → Bool) : ∃ x, family a = residual m d P x := by
  let x : X := fun j => ∃ i, fixed i = j ∧ a i = true
  have one (i : Split m d P) : read m d P x i = a i := by
    apply Bool.eq_iff_iff.mpr
    simp only [read,decide_eq_true_iff,x]
    exact ⟨fun ⟨j,h,hj⟩ => fixed_inj h ▸ hj, fun hi => ⟨i,rfl,hi⟩⟩
  have off : ¬live m d P x := by
    rintro (⟨j,hj,a1,a2,⟨i,hi,_⟩,_⟩|⟨j,hj,h',_,⟨i,hi,_⟩⟩)
    · rcases i.property with h|h
      · rw [fixed,ite_eq_left h.1] at hi
        exact h.2 (by rw [hi]; exact a2)
      · rw [fixed,ite_eq_right h.1] at hi
        omega
    · unfold fixed at hi
      split_ifs at hi <;> omega
  refine ⟨x,?_⟩
  funext y
  apply propext
  rw [decomp, funext one,or_iff_right off]

theorem exact_count (m d : ℕ) (P : X) :
    ∃ R : Finset Output, (∀ g, g ∈ R ↔ ∃ x, g = residual m d P x) ∧
      R.card = 2 ^ Fintype.card (Split m d P) + if trigger m d P then 1 else 0 := by
  let R := Finset.univ.image (@family m d P)
  let top : Output := fun _ => True
  have count : R.card = 2 ^ Fintype.card (Split m d P) := by
    unfold R
    rw [Finset.card_image_of_injective _ inj]
    simp
  have notin : top ∉ R := by
    intro h
    obtain ⟨a,_,he⟩ := Finset.mem_image.mp h
    have hx := congrFun he (fun _ => False)
    simp [top,family,idle] at hx
  refine ⟨if trigger m d P then insert top R else R,?_,?_⟩
  · intro g
    constructor
    · intro hg
      have hR : g ∈ R → ∃ x, g = residual m d P x := by
        intro h
        obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
        exact realize a
      split at hg
      · rename_i ht
        rcases Finset.mem_insert.mp hg with e|h
        · refine ⟨fun _ => True,?_⟩
          rw [e]
          funext y
          apply propext
          rw [decomp]
          have hl : live m d P (fun _ => True) := by simpa [live,trigger] using ht
          simp [hl,top]
        · exact hR h
      · exact hR hg
    · rintro ⟨x,rfl⟩
      by_cases h : live m d P x
      · have ht : trigger m d P := by
          rcases h with ⟨j,hj,a,b,_⟩|⟨j,hj,h',a,_⟩
          · exact .inl ⟨j,hj,a,b⟩
          · exact .inr ⟨j,hj,h',a⟩
        have e : residual m d P x = top := by
          funext y;apply propext;rw [decomp];simp [h,top]
        rw [ite_eq_left ht,e]
        exact Finset.mem_insert_self _ _
      · have e : residual m d P x = family (read m d P x) := by
          funext y; apply propext;rw [decomp,or_iff_right h]
        have hm : residual m d P x ∈ R := Finset.mem_image.mpr
          ⟨read m d P x, Finset.mem_univ _, e.symm⟩
        split
        · exact Finset.mem_insert_of_mem hm
        · exact hm
  · split
    · rw [Finset.card_insert_of_notMem notin,count]
    · simp [count]
end R12.Residual
