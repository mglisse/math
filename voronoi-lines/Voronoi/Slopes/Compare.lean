import Voronoi.Slopes.Steep

/-!
# Recovering properness from any fixed tournament on the edges
-/

namespace Voronoi.Slopes

open Finset Log Log.Cut Log.Cut.Overlap Compression Fast Chase Dash
open scoped Classical
noncomputable section

variable {α β ι : Type} {V : Bool → α → β} {E F S T : Finset α}
variable {P : α → α → Prop} {a b : Bool} {e f g : α} {k r n M : ℕ}

theorem proper (u : Tournament fun _ : Unit => P) {d : α → ℕ} (x : Clear V E (P) d k M) :
    Proper V E d k M := by
  have cmp ⦃e f : α⦄ (t : e ≠ f) : P e f ∨ P f e :=
    or_iff_not_imp_left.mpr (u.flip () t)
  have change ⦃a e f⦄ (l : e ∈ E) (r : f ∈ E) (eq : V a e = V a f) (b : ascend d e f) :
      P e f := by
    exact (cmp (fun q => (ne_of_lt b) (congrArg d q))).resolve_right fun v =>
      (not_lt_of_ge (x.strict r l eq.symm v).le) b
  refine ⟨x.cap,?_,fun _ _ _ _ _ t l r => x.arms t (l.replace change) (r.replace change)⟩
  intro a e f l r eq ne
  exact (cmp ne).elim (fun b => (x.strict l r eq b).ne)
    (fun b => (x.strict r l eq.symm b).ne')

end
end Voronoi.Slopes
