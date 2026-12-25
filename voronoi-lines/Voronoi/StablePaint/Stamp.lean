import Voronoi.StablePaint.Entry

/-!
# The two roles and all indices of one stamp
-/

namespace Voronoi.StablePaint

open Finset AffinePieces Compression Fast
open scoped Classical
noncomputable section

variable {α β ι : Type} {W : Finset α} {t : ι → α → ℝ} {Y : ι → α → Track β}
variable {k n h b m j i M : ℕ} {a : Bool} {e : β}

theorem Plain.last (p : Plain t W Y) (h : ℕ) :
    Plain t W (fun j x => suffix h (Y j x)) :=
  fun a i e => p a (h+i) e

def Bounded (W : Finset α) (Y : ι → α → Track β) (M : ℕ) :=
  ∀ j x, x ∈ W → ∀ a i e, Y j x a i e ≤ M

theorem Plain.first (p : Plain t W Y) (v : Bounded W Y M) (h : ℕ) :
    Plain t W (fun j x => back h M (Y j x)) :=
  fun a i e => (p a (h-i) e).reverse (fun j x m => v j x m a (h-i) e)

variable [Fintype ι] [LinearOrder ι]

theorem Plain.stamped (p : Plain t W Y) (s : Ordered W t) (h : ℕ) (e : β) :
    Stable W ((h+1)*(2*47)) (fun j x => stamp h (Y j x) e) := by
  rw [← Fintype.card_fin (h+1),← Fintype.card_bool]
  exact combine _ fun i => combine _ (p.entry s h e i)

end
end Voronoi.StablePaint
