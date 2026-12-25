import Voronoi.CourseSeries.Nearby

/-!
# One choice of contact and one contact color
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

theorem direct (cfg : Plan d b J c ε η R H) (r : Breadth.Course S c ε η R w tag val φ)
    (tall : ∀ i ∈ S.M, S.d i ≤ S.r i) {T : Table S Z (b+1)}
    (p : Series T V E L w Y (gap H η))
    (small : ∀ e ∈ E, ∀ i, Stays T w Y (gap H η) e i false)
    (color : ∀ e ∈ E, ∀ i, code T tag e i = j₀) :
    ThinAt V E (J*L) := by
  have v : Fixed T V E L w Y (gap H η) H :=
    ⟨p,cfg.high,le_max_left ..,small⟩
  have g : 20000 ≤ η*gap H η := (div_le_iff₀' cfg.setup.ph).mp (le_max_right ..)
  let f : Fin b → Fin (b+1) := Fin.succ
  let U := SmallTurns.traced T 0 f
  have s : Spaced U V E w η R := by
    intro a e m z u h i j lt
    right
    change 16384*w (T.X (f i) e) < η*w (T.X (f j) z)
    have t := p.later _ _ m _ u h (f i) (f j) (Fin.succ_lt_succ_iff.mpr lt)
    linarith only [mul_le_mul_of_nonneg_right g (p.pos m (f i)).le,p.pos m (f i),
      mul_le_mul_of_nonneg_left t cfg.setup.ph.le]
  have q : CourseRows.Nearby U V E L w H := v.nearby f (fun _ => Fin.succ_pos _)
  exact cfg.test (run (j₀:=j₀) cfg q r tall s (fun _ m i => color _ m (f i))) le_rfl

theorem single (cfg : Plan d b J c ε η R H) (r : Breadth.Course S c ε η R w tag val φ)
    (tall : ∀ i ∈ S.M, S.d i ≤ S.r i) {T : Table S Z (b+1)}
    (p : Series T V E L w Y (gap H η)) {u : Bool × Fin q}
    (s : ∀ e ∈ E, ∀ i, Same T w Y (gap H η) tag e i u) :
    ThinAt V E (J*L) := by
  obtain ⟨a,j⟩ := u
  cases a
  · exact direct (j₀:=j) cfg r tall p (fun _ m i => (s _ m i).1) (fun _ m i => (s _ m i).2)
  exact flip_thin (direct (j₀:=j) cfg r tall (series p)
    (fun _ m i => (s _ m i).1) (fun _ m i => (s _ m i).2))

end
end Voronoi.CourseSeries
