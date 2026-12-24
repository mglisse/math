import Voronoi.Sprint.Scores

/-!
# Three reserved extensions from either endpoint
-/

namespace Voronoi.Dash

open Finset Fast Compression Chase Sprint
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T U W : Finset α}
variable {P Q : α → α → Prop} {a : Bool} {e f g x y z u v w : α}
variable {c : α → ℕ} {p q : Track α} {Z : Bool → ℕ → α → α}
variable {C : Stamp h}

structure Reserve (V : Bool → α → β) (T U : Finset α) (P : α → α → Prop) : Prop where
  sub : U ⊆ T
  extra : ∀ ⦃e⦄, e ∈ U → ∀ a, ∃ u v w, Move V T P (!a) e u ∧
    Move V T P a u v ∧ Move V T P (!a) v w

theorem reserve (s : Supported V T E P) (t : Supported V E F P)
    (u : Supported V F U P) : Reserve V T U P := by
  refine ⟨(u.1.trans t.1).trans s.1,?_⟩
  intro e m a
  obtain ⟨x,b⟩ := follow u m (!a)
  obtain ⟨y,c⟩ := follow t b.new a
  obtain ⟨z,d⟩ := follow s c.new (!a)
  exact ⟨x,y,z,move_mono b (t.1.trans s.1),move_mono c s.1,d⟩

theorem Reserve.jump (r : Reserve V T U P) (m : e ∈ U) (a : Bool) :
    ∃ z, Move V T P (!a) e z := by
  obtain ⟨x,_,_,b,_⟩ := r.extra m a
  exact ⟨x,b⟩

theorem turned (m : Move V T P a e f) : Move V T (rev P) a f e :=
  ⟨m.new,m.old,m.keep.symm,m.bigger⟩

end
end Voronoi.Dash
