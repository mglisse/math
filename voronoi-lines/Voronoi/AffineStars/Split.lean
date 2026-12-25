import Voronoi.AffineStars.Once

/-!
# Handling the two incident orders on a graph of pairs
-/

namespace Voronoi.AffineStars

open Finset Fast Reach OffsetOrder OffsetWalks Slopes MiddleLayers
open WeakOrder (Sketch)
open scoped Classical
noncomputable section

variable {α β ι : Type} {E F S T U W : Finset (α × α)}
variable {V : Bool → α × α → β} {P : α × α → α × α → Prop}
variable {a b τ : Bool} {e f g x y z u v w : α × α}
variable {i j : ι} {I J : Finset ι} {k r n h m l d : ℕ}
variable {p : α → Form} {t : ι → α × α → ℝ} {Y : α × α → ι → Sketch α h}
variable {o o' : Sketch α h}

abbrev Clone (α : Type) := α × Finset (α × α)

def Retains (V : Bool → α × α → β) :=
  ∀ ⦃e f a⦄, V a e = V a f → ends a e = ends a f

theorem Retains.refines (v : Retains V) : WalkCharts.Refines V :=
  fun _ _ _ l => Meet.at_end (v l)

theorem simple (α : Type) : StarLayers.Simple (ends (β:=α)) :=
  fun _ _ x y => Prod.ext x y

variable [Fintype ι] [LinearOrder ι]

theorem freeze (s : Sweep E Y p t k l) (d₀ : F ⊆ E)
    {B : ℕ} (y : I.card ≤ B) (g : 4*m < I.card) (pos : 0 < d)
    (test : ∀ S ⊆ F, ∀ J ⊆ I, m < J.card → ∀ V : Bool → α × α → Clone α, ∀ P,
      Retains V → StarLayers.Fixed V S J (colors E Y) P → Compression.ThinAt V S d) :
    Compression.ThinAt ends F (OrderedLayers.lossAt B d (2*B+1)) :=
  StarLayers.count (simple _) (s.crossings d₀ I) y g pos fun S b J w r _ P u =>
    test S b J w r _ P (fun _ _ _ x => StarLayers.base x) u

end
end Voronoi.AffineStars
