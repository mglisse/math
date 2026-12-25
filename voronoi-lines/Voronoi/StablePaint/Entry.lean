import Voronoi.StablePaint.Track

/-!
# At most 47 exceptional layers per entry
-/

namespace Voronoi.StablePaint

open Finset AffinePieces Compression Fast
open scoped Classical
noncomputable section

variable {α β ι : Type} {W : Finset α} {t : ι → α → ℝ} {Y : ι → α → Track β}
variable {k n h b m j i M : ℕ} {a : Bool} {e : β}

variable [Fintype ι] [LinearOrder ι]

theorem Plain.entry (p : Plain t W Y) (s : Ordered W t) (h : ℕ) (e : β)
    (i : Fin (h+1)) (a : Bool) :
    Stable W 47 (fun j x => stamp h (Y j x) e i a) := by
  have b := (p (!a) i e).lt (p a i e) s
  have d := (p.widths s i e).le (p.widths s (i+1) e) s
  have f := ((p.widths s i e).times 64).lt (p.widths s (i+1) e) s
  have g := ((p.spans s a i e).times 2).le (p.spans s (!a) i e) s
  convert b.prod (d.prod (f.prod g)) using 1
  funext j x
  simp [stamp,high]

end
end Voronoi.StablePaint
