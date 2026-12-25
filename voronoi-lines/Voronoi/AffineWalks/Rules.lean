import Voronoi.RationalGrid.Transform
import Voronoi.StablePaint.Density

/-!
# Testing affine colors in different neighborhoods at different heights
-/

namespace Voronoi.AffineWalks

open Finset Log Compression Fast Chase OffsetWalks WalkCharts Slopes StablePaint AffinePieces
open scoped Classical
noncomputable section

variable {α β : Type} {V : Bool → α × α → β} {E F S T U W : Finset (α × α)}
variable {P Q : α × α → α × α → Prop} {a : Bool} {e f g u v x y z : α × α}
variable {k r n h m i j M : ℕ} {Z : Bool → ℕ → α × α → α × α}
variable {A : Palette 4}
variable {ι : Type} [LinearOrder ι] {t z₀ : ι → α × α → ℝ}
variable {p L : α × α → Form} {D : ι → α × α → α × α → ℕ}

/-- At each layer i an observation edge z chooses a height.
The arm inequality is required on that chart only. -/
structure LocalOrder (V : Bool → α × α → β) (E : Finset (α × α))
    (P : α × α → α × α → Prop) (p : α × α → Form)
    (t : ι → α × α → ℝ) (k : ℕ) : Prop where
  times : ∀ e ∈ E, Ordered (near E e (reach k)) t
  face : ∀ i z, z ∈ E → ∀ ⦃e f a n⦄, Face V (near E z (radius k)) P n a e f →
    n ≤ k+11 → value (p e) (t i z) < value (p f) (t i z)

/-- The length-zero comparison is the strict order on a star. -/
theorem adjacent (j : e ∈ S) (l : f ∈ S) (v : V a e = V a f) (q : P e f) :
    Face V S P 0 (!a) e f := by
  have y : Arm V S P e (!(!a)) 1 f := by
    rw [Bool.not_not]
    exact .step j v q (.start l)
  exact .of_arms (.start (a:=!a) j) y

end
end Voronoi.AffineWalks
