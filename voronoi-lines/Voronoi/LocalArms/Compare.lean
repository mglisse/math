import Voronoi.LocalArms.Failures

/-!
# Exceptions may depend on the pair of arms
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

theorem Chosen.checks (q : Chosen V E F S P I Y R p t k l) (v : U ⊆ S) (y : J ⊆ I)
    (u : Common U J Y R τ) :
    MiddleLayers.Checks V U P J (RawArms.gap p) t k (failures k l) := by
  intro z a e f r n h l B j m
  have b := q.subset v
  obtain ⟨W,w,c,r'⟩ := RawArms.smaller h
  have w' : W ⊆ U := fun _ p => (mem_near.mp (w p)).last
  have x := w'.trans v
  have g : W ⊆ near E z (WalkCharts.radius k) :=
    fun _ p => mem_near.mpr ((mem_near.mp (w p)).sub b)
  obtain ⟨i,o,d⟩ := (q.success (b a) x g (by omega)).meet m
  exact ⟨i,o,q.lt (τ:=τ) x ⟨b a,y (j o),g,fun _ p => u _ (w' p) i (j o),d⟩ r'⟩

end
end Voronoi.LocalArms
