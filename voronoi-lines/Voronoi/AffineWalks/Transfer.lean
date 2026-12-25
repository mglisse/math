import Voronoi.AffineWalks.Chart

/-!
# Moving both the functions and the observations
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

variable {y₀ : ι × (α × α) → ℝ} {c : ι × (α × α) → α × α → ℕ}

theorem LocalOrder.scheme (s : LocalOrder V E P p t k)
    (d : RationalGrid.Grid (Function.uncurry t) p y₀ L c M) :
    Scheme V E P (Function.curry c) L (Function.curry y₀) k M := by
  refine ⟨?_,fun _ _ _ _ => d.exact _ _,fun _ _ _ _ => d.cap _ _,
    fun i _ m => s.clear d i m⟩
  intro e m i j l x a y b
  exact d.times (i,x) (j,y) (s.times e m l x a y b)

end
end Voronoi.AffineWalks
