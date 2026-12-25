import Voronoi.AffineStars.Times

/-!
# Only initial and final segments of the layers occur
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

variable [Fintype ι] [LinearOrder ι]

theorem Sweep.once (s : Sweep E Y p t k l) (m : x ∈ E) (n : y ∈ E)
    (eq : ends a x = ends a y) (d : x ≠ y) (I : Finset ι) :
    OrderedLayers.Once I (colors E Y a) x y := by
  have v := (s.increase (center_mem a m).1).monotone
  have u := s.read m n eq d
  rcases le_total (line p a x).1 (line p a y).1 with g|g
  · exact .inr fun i _ j _ h q => (u j).mpr (past g (v h) ((u i).mp q))
  exact .inl fun i _ j _ h q => (u i).mpr (prior g (v h) ((u j).mp q))

theorem Sweep.crossings (s : Sweep E Y p t k l) (d : F ⊆ E) (I : Finset ι) :
    StarLayers.Crossings ends F I (colors E Y) :=
  fun _ _ m _ n ne eq => s.once (d m) (d n) eq ne I

end
end Voronoi.AffineStars
