import Voronoi.LocalArms.Compare

/-!
# A single exponential for a class with fixed incident orders and sign
-/

namespace Voronoi.LocalArms

open Finset Fast Reach OffsetOrder OffsetWalks Slopes MiddleLayers AffineStars StarChecks Compression Chase
open WeakOrder (Sketch)
open scoped Classical
noncomputable section

variable {α β ι : Type} {E F S T U W : Finset (α × α)}
variable {V : Bool → α × α → β} {P : α × α → α × α → Prop}
variable {a b τ : Bool} {e f g x y z u v w : α × α}
variable {i j : ι} {I J : Finset ι} {k r n h m l d : ℕ}
variable {p : α → Form} {t : ι → α × α → ℝ} {Y : α × α → ι → Sketch α h}
variable {o o' : Sketch α h}
variable {R : Bool → α × α → α × α}

variable [Fintype ι] [LinearOrder ι]

def layers (k l : ℕ) := MiddleLayers.length (failures k l)
def price (r : ℕ) := 2^((r+1)*916+469)

theorem graph [Fintype α] (q : Chosen V E F S P I Y R p t (11*r+1) l)
    (v : U ⊆ S) (y : J ⊆ I) (u : Common U J Y R τ)
    (m : layers (11*r+1) l ≤ J.card) (h₀ : Towers.logStar (Fintype.card α)+2 ≤ r) :
    ThinAt V U (price r) :=
  MiddleLayers.graph
    (q.sweep.times.mono (q.subset v) (subset_univ J)
      (by unfold zone WalkCharts.radius; omega))
    (q.checks v y u) m q.same.refines q.fixed.tournament h₀

end
end Voronoi.LocalArms
