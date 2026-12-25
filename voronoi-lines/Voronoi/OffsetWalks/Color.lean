import Voronoi.OffsetWalks.Monotone

/-!
# A global coloring from the local tests
-/

namespace Voronoi.OffsetWalks

open Finset OffsetOrder Fast
open scoped Classical
noncomputable section

variable {β : Type} {S T E : Finset (β × β)} {a : Bool}
variable {x y u v w b d z g i j : β} {e f k : β × β} {m n h r : ℕ}
variable {D : Ranges β}

variable [Fintype β]

theorem ordered (s : Local D E h) (m : e ∈ E) (n : f ∈ E)
    (v : ends a e = ends a f) (ne : e ≠ f) : color D e ≠ color D f := by
  rcases e with ⟨x,b⟩
  rcases f with ⟨y,d⟩
  cases a
  · change x = y at v
    subst y
    exact common_row s m n ne
  change b = d at v
  subst d
  exact common_col s m n ne

theorem proper (s : Local D E h) :
    Fast.Proper ends E (color D) h (2*Fintype.card β) := by
  refine ⟨fun _ _ => bounded .., fun _ _ _ => ordered s, ?_⟩
  intro n e a f g l u v
  exact compare (s.arms l (u.replace (fun _ _ _ _ _ _ p => rise p))
    (v.replace (fun _ _ _ _ _ _ p => rise p)))

end
end Voronoi.OffsetWalks
