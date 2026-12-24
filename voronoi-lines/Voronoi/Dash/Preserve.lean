import Voronoi.Dash.Paint

/-!
# Recovering the fast walk condition from a compatible strict order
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
variable {B : Bool → α → ℕ}
variable {A : Palette H}

theorem preserve {d : α → ℕ} (x : Clear V U (earlier c) d k M) :
    Proper V U d k M := by
  have cmp ⦃e f : α⦄ (t : e ≠ f) : earlier c e f ∨ earlier c f e :=
    or_iff_not_imp_left.mpr ((wins (fun _ : Unit => c)).flip () t)
  have change ⦃a e f⦄ (l : e ∈ U) (r : f ∈ U) (eq : V a e = V a f) (b : ascend d e f) :
      earlier c e f := by
    exact (cmp (fun q => (ne_of_lt b) (congrArg d q))).resolve_right fun v =>
      (not_lt_of_ge (x.strict r l eq.symm v).le) b
  refine ⟨x.cap,?_,fun _ _ _ _ _ t l r => x.arms t (l.replace change) (r.replace change)⟩
  intro a e f l r eq ne
  exact (cmp ne).elim (fun b => (x.strict l r eq b).ne)
    (fun b => (x.strict r l eq.symm b).ne')

end
end Voronoi.Dash
