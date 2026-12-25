import Voronoi.SmallStars.Charges

/-!
# Distinct partners at a vertex of the simplified graph
-/

namespace Voronoi.SmallStars

open Finset GraphCopies LocalLists Endpoint Compression
open scoped Classical
noncomputable section

variable {Z β α : Type} {E F H W U : Finset Z} {V : Bool → Z → β} {l : Z → α × α}
variable {a o : Bool} {e x y z u v : Z} {L J n m : ℕ} {P R : Z → Z → Prop}

open StarTriples

theorem partner (q : Bounded V l E L) (s : Simple V l E)
    (m : e ∈ E) (h : x ∈ E) (t : V a e = V a x) (u : side (!a) (l e) = side (!a) (l x)) :
    e = x := by
  apply s a _ m _ h t
  have v := q.fixed a m h t
  cases a
  · exact Prod.ext v u
  exact Prod.ext u v

theorem partners (q : Bounded V l E L) (s : Simple V l E)
    (g : U ⊆ E) (m : Meet V U a) :
    (U.image fun e => side (!a) (l e)).card = U.card :=
  card_image_of_injOn fun _ h _ i t => partner q s (g h) (g i) (m _ h _ i) t

end
end Voronoi.SmallStars
