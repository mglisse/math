import Voronoi.AffineWalks.Rules

/-!
# Strict arm inequalities persist on the rational grid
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

theorem LocalOrder.clear (s : LocalOrder V E P p t k)
    (d : RationalGrid.Grid (Function.uncurry t) p y₀ L c M) (i : ι) (m : z ∈ E) :
    Clear V (near E z (radius k)) P (c (i,z)) (k+11) M := by
  refine ⟨fun _ _ => d.cap _ _,?_,?_⟩
  · intro a e f j l u h
    exact d.order (i,z) e f (s.face i z m (adjacent j l u h) (Nat.zero_le _))
  intro n e a f g l u v
  exact d.order (i,z) f g (s.face i z m (Face.of_arms u v) l)

end
end Voronoi.AffineWalks
