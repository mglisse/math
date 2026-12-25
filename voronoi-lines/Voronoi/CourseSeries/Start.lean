import Voronoi.CourseRows.Graph
import Voronoi.EscapeRows.Estimate

/-!
# Reserving the first row in a series of assigned diameters
-/

namespace Voronoi.CourseSeries

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps RadialKeys AnchorRows CourseRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → ℝ} {tag : Breadth.Keys S q} {j₀ : Fin q}
variable {val : Breadth.Value S} {φ : Breadth.Scale}

def gap (H η : ℝ) := max (4*H) (20000/η)

theorem large (cfg : Plan d b J c ε η R H) : 1 ≤ gap H η :=
  le_trans (by linarith only [cfg.high]) (le_max_left ..)

structure Fixed (T : Table S Z n) (V : Bool → Z → β) (E : Finset Z) (L : ℕ)
    (w : Finset S.label → ℝ) (Y : Z → R3) (G H : ℝ) : Prop
    extends Series T V E L w Y G where
  highH : 2 ≤ H
  margin : 4*H ≤ G
  pin : ∀ e ∈ E, ∀ i j, G*‖contact T i e false-Y e‖ ≤ w (T.X j e)

namespace Fixed
variable (p : Fixed T V E L w Y G H)
include p

theorem ph : 0 < H := by linarith only [p.highH]

theorem pg : 0 < G := by linarith only [p.margin,p.highH]

theorem prev (m : e ∈ E) (u : z ∈ E) (eq : V a e = V a z) (lt : l < i) :
    w (T.X l z) ≤ w (T.X i e) :=
  (le_mul_of_one_le_left (p.pos u l).le (by linarith only [p.margin,p.highH] : 1 ≤ G)).trans
    (p.later _ _ u _ m eq.symm _ _ lt)

theorem small (m : e ∈ E) (u : z ∈ E) (eq : V a e = V a z) (lt : l < i) :
    H*S.d (T.X l z) ≤ w (T.X i e) :=
  (mul_le_mul (by linarith only [p.margin,p.highH] : H ≤ G)
    (p.high _ (p.outer _ u l).mem) (S.positive_d _ (p.outer _ u l).mem).le p.pg.le).trans
    (p.later _ _ u _ m eq.symm _ _ lt)

theorem chord (m : e ∈ E) (i) (o : Bool) :
    ‖contact T i e false-contact T i e o‖ ≤ S.d (T.X i e) := by
  rw [← dist_eq_norm]
  have x := p.outer _ m i
  cases o
  · exact (S.s.mark _ x.mem).spread _ x.left _ x.left
  exact (S.s.mark _ x.mem).spread _ x.left _ x.right

end Fixed

end
end Voronoi.CourseSeries
