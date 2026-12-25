import Voronoi.StablePaint.Stamp

/-!
# A common palette at every observation in some layer
-/

namespace Voronoi.StablePaint

open Finset AffinePieces Compression Fast
open scoped Classical
noncomputable section

variable {α β ι : Type} {W : Finset α} {t : ι → α → ℝ} {Y : ι → α → Track β}
variable {k n h b m j i M : ℕ} {a : Bool} {e : β}

variable [Fintype ι] [LinearOrder ι]

def layers := 1787

theorem Plain.painted (p : Plain t W Y) (s : Ordered W t) (v : Bounded W Y M) (e : β) :
    Stable W 1786 (fun j x => paint 4 M (Y j x) e) :=
  (p.stamped s 8 e).prod (((p.last 4).stamped s 4 e).prod
    ((p.first v 4).stamped s 4 e))

theorem Plain.choose (p : Plain t W Y) (s : Ordered W t) (v : Bounded W Y M) (e : β)
    (w : W.Nonempty) (l : layers ≤ Fintype.card ι) :
    ∃ i A, ∀ x ∈ W, paint 4 M (Y i x) e = A := by
  obtain ⟨i,u⟩ := ExceptFor.one (p.painted s v e) l
  obtain ⟨y,m⟩ := w
  exact ⟨i,_,fun x n => u x n y m⟩

end
end Voronoi.StablePaint
