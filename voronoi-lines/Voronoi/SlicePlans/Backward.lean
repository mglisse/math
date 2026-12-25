import Voronoi.SlicePlans.Forward

/-!
# Checks with the roles interchanged
-/

namespace Voronoi.SlicePlans

open Finset Set Filter Exponent Exponent.Nearest Exponent.LiftedSlice Exponent.Count Exposure Exposure.Flow LinearSlice Log.Wall OffsetWalks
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

theorem back (u : Slabs S δ E f.U D s L H B r r' k) (v : Separates S B f) (paths : Paths n) :
    AffineStars.Back E (scenes u v) k (loss d n) := by
  intro z m e j g l
  exact check u v m (e:=e.swap) (g:=g.swap) u.roles.diff.symm paths
    (u.roles.color (mem_near.mp j).last).symm (u.roles.color (mem_near.mp l).last).symm
    (swapped u m j) (swapped u m l)

end
end Voronoi.SlicePlans
