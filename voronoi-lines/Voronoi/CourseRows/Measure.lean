import Voronoi.CourseRows.Data

/-!
# The stretched distance is small even when the pinned labels differ
-/

namespace Voronoi.CourseRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps Breadth
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → ℝ} {tag : Breadth.Keys S q} {j₀ : Fin q}
variable {val : Breadth.Value S} {φ : Breadth.Scale}

namespace Nearby
variable (p : Nearby T V E L w H)
include p

variable (f : Transverse.Gauge S φ S.d)
include f

theorem to_core (m : e ∈ E) (i j) (o : Bool) :
    H*dist (φ (contact T i e false)) (φ (T.Q e o)) ≤ 2*w (T.X j e) := by
  apply (mul_le_mul_of_nonneg_left (dist_triangle _ (φ (T.Q e false)) _) p.pos.le).trans
  rw [p.along f m i,mul_add,two_mul]
  exact add_le_add (p.near false _ m _ m rfl i j _)
    ((mul_le_mul_of_nonneg_left (p.side f m o) p.pos.le).trans (p.small false _ m _ m rfl j))

theorem neighbor (m : e ∈ E) (u : z ∈ E) (eq : V a e = V a z) (i j) :
    H*dist (φ (contact T j z false)) (φ (T.Q z a)) ≤ 2*w (T.X i e) := by
  apply (mul_le_mul_of_nonneg_left (dist_triangle _ (φ (T.Q z false)) _) p.pos.le).trans
  rw [p.along f u j]
  rw [mul_add,two_mul]
  exact add_le_add (p.other _ _ m _ u eq i j)
    ((mul_le_mul_of_nonneg_left (p.side f u a) p.pos.le).trans (p.small _ _ m _ u eq i))

theorem shared (m : e ∈ E) (u : z ∈ E) (eq : V a e = V a z) (i) :
    H*dist (φ (T.Q e a)) (φ (T.Q z a)) ≤ 2*w (T.X i e) := by
  rw [p.across f m u eq]
  apply (mul_le_mul_of_nonneg_left (dist_triangle_left _ _ (contact T i e false)) p.pos.le).trans
  rw [mul_add,two_mul]
  exact add_le_add (p.near false _ m _ m rfl i i a) (p.near _ _ m _ u eq i i a)

/-- Move along the first label, across the initial pair, along
the common label, and back through the other initial pair. -/
theorem measure (m : e ∈ E) (u : z ∈ E) (eq : V a e = V a z) (i j) :
    H*dist (φ (contact T i e false)) (φ (contact T j z false)) ≤ 6*w (T.X i e) := by
  have t := dist_triangle (φ (contact T i e false)) (φ (T.Q e a)) (φ (contact T j z false))
  have b := dist_triangle_right (φ (T.Q e a)) (φ (contact T j z false)) (φ (T.Q z a))
  linarith only [mul_le_mul_of_nonneg_left t p.pos.le,mul_le_mul_of_nonneg_left b p.pos.le,
    p.to_core f m i i a,p.neighbor f m u eq i j,p.shared f m u eq i]

end Nearby

end
end Voronoi.CourseRows
