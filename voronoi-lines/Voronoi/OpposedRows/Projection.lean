import Voronoi.OpposedRows.Records
import Voronoi.SmallStars.Projected

/-!
# The density bound for a single role pair
-/

namespace Voronoi.OpposedRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression Towers LocalLists StationWalks ContactOrder
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F H W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N O P Q B : R3} {t : Fin b ↪o Fin n} {σ : Bool → Bool}
variable {f : Frame R3} {I I' : Finset S.label} {l l' : S.label}

variable {R : TestGraph S 0} {z₀ : R.edge → Z}

variable {T : Table S Z (b+1)}

theorem simple (test : RisingRows.Test d 0 b) (p : Seen T V E L) (u : High S U D)
    (w : Ordered T V E U σ 4) (g : Spread T V E) (opp : σ true ≠ σ false)
    (t : Simple V T.l E) (ne : r ≠ s) (colors : Colors T E r s) : ThinAt V E 2 := by
  apply SmallStars.continuing
  apply SmallStars.few
  intro F sub h
  have sm : Simple V T.l F := fun a _ l _ m => t a _ (sub l) _ (sub m)
  have c := ends test (p.sub sub) u (w.sub sub) (g.sub sub) opp h ne (fun _ m => colors _ (sub m))
  exact SmallStars.projected (p.copies.sub sub) sm c (fun _ m => mem_image_of_mem T.l m)

theorem sparse (test : RisingRows.Test d 0 b) (p : Seen T V E L) (u : High S U D)
    (w : Ordered T V E U σ 4) (g : Spread T V E) (opp : σ true ≠ σ false) :
    ThinAt V E ((L+1)^2 * (16*2)) := by
  refine GraphCopies.classes p.copies ?_
  intro F sub sm
  refine (p.sub sub).roles ?_
  intro H h r s ne colors
  have t := h.trans sub
  exact simple test (p.sub t) u (w.sub t) (g.sub t) opp
    (fun a _ l _ m => sm a _ (h l) _ (h m)) ne colors

end
end Voronoi.OpposedRows
