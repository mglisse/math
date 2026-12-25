import Voronoi.SlicePlans.Backward

/-!
# Graph bound for the actual planes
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

theorem sweep (u : Slabs S δ E f.U D s L H B r r' k) (v : Separates S B f) (paths : Paths n) :
    AffineStars.Sweep E (scenes u v) (profile f ∘ S.L ∘ δ) B k (loss d n) :=
  ⟨u.times,fun z _ => rank u v z,fun z _ e _ => side u v e z,valid u v paths,
    fun _ _ _ a e m g l eq ne h => u.roles.simple a e m g l eq ne (same u v h)⟩

theorem graph [Fintype α] (u : Slabs S δ E N D s L H B r r' (11*J+1)) (v : ‖N‖ = 1)
    (paths : Paths n) (many : SlidePrice.need J (loss d n) ≤ b)
    (cap : Towers.logStar (Fintype.card α)+2 ≤ J) :
    Compression.ThinAt OffsetOrder.ends E (SlidePrice.price b J) := by
  obtain ⟨f,rfl,a⟩ := axes v u.avoid
  have diff : ∀ e ∈ E, ∀ i, (scenes u a e i).r e.1 ≠ (scenes u a e i).r e.2 := by
    intro e m i l
    obtain ⟨x,y⟩ := u.roles.color m
    exact u.roles.diff (x.symm.trans ((congrArg S.color (same u a l)).trans y))
  have g := SlidePrice.graph (sweep u a paths) (back u a paths) diff
    (by rwa [Fintype.card_fin]) cap
  rwa [Fintype.card_fin] at g

end
end Voronoi.SlicePlans
