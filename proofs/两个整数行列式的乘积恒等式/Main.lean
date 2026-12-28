import Mathlib

-- Formalized with Codex assistance.
theorem OG.Sd565d23b73b09ca7889c198af3ac3bc4 :
    ∀ a b c d u v w z h : ℤ, u*a+w*(c+h*a) = 1 → u*b+w*(d+h*b) = -1 → v*a+z*(c+h*a) = -1 → v*b+z*(d+h*b) = -1 → (a*d-b*c)*(u*z-v*w) = -2 := by
  intro a b c d u v w z h h1 h2 h3 h4
  have e := congrArg₂ (fun x y : ℤ => x*y) h1 h4
  have f := congrArg₂ (fun x y : ℤ => x*y) h2 h3
  linear_combination e - f
