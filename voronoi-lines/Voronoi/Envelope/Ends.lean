import Voronoi.Columns
import Voronoi.Exponent.PolynomialVectors

/-!
# The lower endpoint, the upper endpoint and a whole ruling
-/

namespace Voronoi.Envelope

open Finset Filter Exponent
open scoped Classical Topology
noncomputable section

variable {α : Type} {S : Finset α} {a b c k x : α}
variable {d e t u v w z l h : ℝ} {M T : Finset ℝ} {m n p q r s : ℕ}

def sides : Finset ℝ := {-1,0,1}

/-- For d = 1 or -1 insist that z be extremal in the indicated
direction. A constraint vanishing everywhere has its own symbol 0. -/
def EndAt (P : ℝ → ℝ) (d z : ℝ) :=
  P z = 0 ∧ (d = 0 → ∀ w, P w = 0) ∧ ∀ w, P w ≤ 0 → d*w ≤ d*z

variable {P Q : ℝ → ℝ}

theorem EndAt.all (p : ∀ w, P w = 0) : EndAt P 0 z :=
  ⟨p _,fun _ => p,fun w _ => by simp⟩

theorem EndAt.unique (p : EndAt P d z) (q : EndAt Q d w)
    (u : P w ≤ 0) (v : Q z ≤ 0) (ne : d ≠ 0) : z = w :=
  mul_left_cancel₀ ne (le_antisymm (q.2.2 z v) (p.2.2 w u))

theorem EndAt.single (p : EndAt P d z) (q : EndAt P d w) (ne : d ≠ 0) : z = w :=
  p.unique q q.1.le p.1.le ne

/-- Two extremal values on the same side both satisfy the opposite
inequality exactly when the two endpoint relations coincide there. -/
def Accepts (P Q : ℝ → ℝ) (d : ℝ) := ∃ z, EndAt P d z ∧ Q z ≤ 0

theorem Accepts.matching (p : Accepts P Q d) (q : Accepts Q P d) :
    EndAt P d = EndAt Q d := by
  obtain ⟨z,h,b⟩ := p
  obtain ⟨w,g,a⟩ := q
  by_cases ne : d = 0
  · have eq : P = Q := funext fun i => (h.2.1 ne i).trans (g.2.1 ne i).symm
    rw [eq]
  have e := h.unique g a b ne
  subst w
  ext i
  exact ⟨fun u => (h.single u ne) ▸ g,fun v => (g.single v ne) ▸ h⟩

/-- A convex quadratic at a root. Only the expansion at that root
is used. No assumption on any other slice is necessary. -/
theorem quadratic {A B : ℝ} (p : 0 ≤ A)
    (f : ∀ w, P w = (w-z)*B+(w-z)^2*A) :
    ∃ d ∈ sides, EndAt P d z := by
  have eq : P z = 0 := by simp [f]
  have u (w) (m : P w ≤ 0) : (w-z)*B ≤ 0 := by
    rw [f] at m
    exact (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) p)).trans m
  rcases lt_trichotomy B 0 with l|rfl|l
  · refine ⟨-1,by simp [sides],eq,(by norm_num),?_⟩
    intro w m
    have := nonneg_of_mul_nonpos_left (u w m) l
    linarith
  · rcases p.eq_or_lt with rfl|v
    · exact ⟨0,by simp [sides],EndAt.all fun w => by simp [f]⟩
    refine ⟨1,by simp [sides],eq,(by norm_num),?_⟩
    intro w m
    by_contra! h
    have nz : 0 < (w-z)^2 := sq_pos_of_pos (by linarith)
    rw [f,mul_zero,zero_add] at m
    exact (mul_pos nz v).not_ge m
  · refine ⟨1,by simp [sides],eq,(by norm_num),?_⟩
    intro w m
    have := nonpos_of_mul_nonpos_left (u w m) l
    linarith

end
end Voronoi.Envelope
