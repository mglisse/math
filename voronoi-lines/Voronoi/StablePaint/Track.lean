import Voronoi.AffinePieces.Reverse
import Voronoi.WalkFees.Class

/-!
# Counting the expressions used for widths and intervals
-/

namespace Voronoi.StablePaint

open Finset AffinePieces Compression Fast
open scoped Classical
noncomputable section

variable {α β ι : Type} {W : Finset α} {t : ι → α → ℝ} {Y : ι → α → Track β}
variable {k n h b m j i M : ℕ} {a : Bool} {e : β}

def Plain (t : ι → α → ℝ) (W : Finset α) (Y : ι → α → Track β) :=
  ∀ a i e, Pieces t W 1 0 (fun j x => Y j x a i e)

variable [Fintype ι] [LinearOrder ι]

theorem Plain.widths (p : Plain t W Y) (s : Ordered W t) (i : ℕ) (e : β) :
    Pieces t W 4 2 (fun j x => width (Y j x) i e) :=
  ((p false i e).sub (p true i e) s).add ((p true i e).sub (p false i e) s)

theorem Plain.spans (p : Plain t W Y) (s : Ordered W t) (a : Bool) (i : ℕ) (e : β) :
    Pieces t W 2 1 (fun j x => span (Y j x) a i e) :=
  (p a (i+1) e).sub (p a i e) s

end
end Voronoi.StablePaint
