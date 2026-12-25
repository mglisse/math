import Voronoi.GraphCopies.Lift

/-!
# Returning an edge bound to indexed copies
-/

namespace Voronoi.GraphCopies

open Finset Endpoint StarTriples Compression OffsetOrder
open scoped Classical
noncomputable section

variable {Z α β γ : Type} {E H : Finset Z} {V : Bool → Z → β} {l : Z → α × α}
variable {L n m k b J : ℕ} {a : Bool} {e x y z u v : Z} {j : β}
variable {F : Z → γ}

theorem transfer (p : Bounded V l E L) (s : Simple V l E)
    (a : ThinAt ends (graph V E) J) : ThinAt V E J := by
  have t := Nat.add_le_add (vertices V E false) (vertices V E true)
  have size := card_image_of_injOn (injective p s)
  apply le_trans (le_of_eq size.symm)
  refine le_trans a (Nat.mul_le_mul_left J ?_)
  unfold Log.Cut.Overlap.mass
  convert t using 1
  congr! 3

end
end Voronoi.GraphCopies
