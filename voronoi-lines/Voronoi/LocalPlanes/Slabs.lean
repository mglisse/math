import Voronoi.LocalPlanes.Translate

/-!
# The local planes give a single affine sweep
-/

namespace Voronoi.LocalPlanes

open Finset Set Filter Exponent Exponent.Nearest Exponent.LiftedSlice Exponent.Count Exposure Exposure.Flow LinearSlice Log.Wall OffsetWalks OffsetOrder ParallelPlanes
open scoped Classical
noncomputable section

variable {d q b n m k h J : ℕ} {S : Sample R3 (some d)}
variable {W : Finset S.label} {i j : S.label} {N X Y : R3} {A : Site R3}
variable {s : S.label → Bool} {F : S.label → S.label → Prop} {r r' : Fin (S.k+2)}
variable {α : Type} {δ : α → S.label}
variable {E T : Finset (α × α)} {e g z : α × α}
variable {L H : α × α → Fin b → ℝ} {B : Fin b → α × α → ℝ}
variable {D : α × α → Fin b → Finset S.label} {t : Fin b}
variable {f : View}
open scoped Topology
variable {c : ℝ} {a : Bool}

theorem Display.slabs (p : Display S δ E N D r r' k) (v : ‖N‖ = 1) (g : Active S N)
    (s : Sections S δ E N D L H k) (pc : 0 < c) (u : Signed S N L H c)
    (o : Planes S E N L H B k c) :
    SlicePlans.Slabs (frame S N c) δ E N D (ParallelPlanes.sign S N)
      (fun z => adjusted c ∘ L z) (fun z => adjusted c ∘ H z) B r r' k := by
  refine ⟨⟨p.roles.diff,fun _ h => p.roles.color h,p.roles.simple⟩,p.swap,active g c,o.avoid,o.inc,o.times,
    fun z _ _ _ l => adjusts pc (s.sep z l),?_⟩
  intro z h e m i
  have a := s.at_edge z h e m i false
  have b := s.at_edge z h e m i true
  have t := p.hit e (mem_near.mp m).last i
  exact ⟨⟨⟨t.mem,t.left,t.right,t.ne⟩,u z (δ e.1) (D e i) i a,u z (δ e.2) (D e i) i b⟩,
    o.track (z:=z) (W:=D e i) (i:=δ e.1) v g a,o.track (z:=z) (W:=D e i) (i:=δ e.2) v g b⟩

theorem Display.thin [Fintype α] (p : Display S δ E N D r r' (11*J+1))
    (v : ‖N‖ = 1) (g : Active S N) (paths : Paths n)
    (many : SlidePrice.need J (SlicePlans.loss d n) ≤ b)
    (cap : Towers.logStar (Fintype.card α)+2 ≤ J) :
    Compression.ThinAt ends E (SlidePrice.price b J) := by
  obtain ⟨L,H,s⟩ := p.sections
  obtain ⟨c,pc,u⟩ := translate (L:=L) (H:=H) v g
  obtain ⟨B,o⟩ := s.planes g c
  exact SlicePlans.graph (S:=frame S N c) (p.slabs v g s pc u o) v paths many cap

theorem Table.thin {E : Finset (S.label × S.label)}
    {D : S.label × S.label → Fin b → Finset S.label} (p : Table S E N D r r' (11*J+1))
    (v : ‖N‖ = 1) (g : Active S N) (paths : Paths n)
    (many : SlidePrice.need J (SlicePlans.loss d n) ≤ b)
    (cap : Towers.logStar (Fintype.card S.label)+2 ≤ J) :
    Compression.ThinAt ends E (SlidePrice.price b J) :=
  p.display.thin v g paths many cap

end
end Voronoi.LocalPlanes
