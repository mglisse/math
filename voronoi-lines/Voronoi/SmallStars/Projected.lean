import Voronoi.SmallStars.Simple
import Voronoi.SixEdges.Orders

/-!
# Two continuing physical pairs give at most two continuing copies at a vertex
-/

namespace Voronoi.SmallStars

open Finset GraphCopies Endpoint StarTriples
open scoped Classical
noncomputable section

variable {Z α β : Type} {E : Finset Z} {V : Bool → Z → β} {l : Z → α × α}
variable {L : ℕ} {R : α → α → Prop}

theorem projected (q : Bounded V l E L) (s : Simple V l E)
    (u : SixEdges.Ends R) (w : ∀ x ∈ E, R (l x).1 (l x).2) :
    Few V E true (fun _ _ => True) (· ≠ ·) := by
  intro U sub m _ p
  rcases U.eq_empty_or_nonempty with h|⟨e,h⟩
  · simp [h]
  have hits : (U.image fun x => (l x).1).card = U.card := partners q s sub m
  rw [← hits]
  apply u (l e).2
  intro x i
  obtain ⟨x,g,rfl⟩ := mem_image.mp i
  obtain ⟨y,k,t,n⟩ := p _ g
  have same : (l x).2 = (l e).2 := q.fixed true (sub g) (sub h) (m x g e h)
  rw [← same]
  refine ⟨w _ (sub g),(l y).2,?_,?_⟩
  · have j : (l x).1 = (l y).1 := q.fixed false (sub g) k t
    rw [j]
    exact w _ k
  exact fun eq => n (partner q s (a:=false) (sub g) k t eq)

end
end Voronoi.SmallStars
