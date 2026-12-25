import Voronoi.AffineStars.Rank

/-!
# A strict comparison persists in one direction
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

theorem past {w q : Form} {z u : ℝ} (g : w.1 ≤ q.1)
    (b : z ≤ u) (l : value w z < value q z) : value w u < value q u := by
  unfold value at *
  linarith only [l,mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr b)]

theorem prior {w q : Form} {z u : ℝ} (g : q.1 ≤ w.1)
    (b : z ≤ u) (l : value w u < value q u) : value w z < value q z := by
  unfold value at *
  linarith only [l,mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr b)]

variable [Fintype ι] [LinearOrder ι]

theorem Sweep.increase (s : Sweep E Y p t k l) (m : z ∈ E) :
    StrictMono (fun i => t i z) :=
  fun _ _ h => s.times.point m (mem_univ _) (mem_univ _) h

end
end Voronoi.AffineStars
