import Voronoi.LongGaps.Choice

/-!
# A factor of four on the same pair of path edges in every local test
-/

namespace Voronoi.LongGaps

open Finset Fast Compression Chase Sprint Dash
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T U W : Finset α}
variable {P Q : α → α → Prop} {a : Bool} {e f g x y z u v w : α}
variable {c : α → ℕ} {p q : Track α} {Z : Bool → ℕ → α → α}
variable {C : Stamp h}

variable {A : Palette H}

theorem separated (rich : Plentiful V H M A) (l : 4 ≤ H)
    (r : Along V S P p (2*H) M (k+2)) (s : Reserve V T U P)
    (early : Supported V S T (rev P)) (late : Supported V S T P)
    (colors : ∀ e ∈ S, paint H M p e = A)
    (w : Face V U P n a e f) (t : n ≤ k) :
    if rises α A then 4*span p a (index α A a) e < span p a (index α A a) f
    else 4*span p a (index α A a) f < span p a (index α A a) e := by
  by_cases y : Uphill α H A.2.1
  · have d : Frame V S T P (suffix H p) H M A.2.1 :=
      ⟨rich.last,y,r.localRules.suffix,
        fun e m => congrArg (fun w : Palette H => w.2.1) (colors e m),late⟩
    simpa only [rises,index,decide_eq_true y,if_true,last_span] using
      increase d l r.suffix s w t
  · have u := (half rich (by omega)).resolve_left y
    have d : Frame V S T (rev P) (back H M p) H M A.2.2 :=
      ⟨rich.first,u,r.localRules.back,
        fun e m => congrArg (fun w : Palette H => w.2.2) (colors e m),early⟩
    have b : base A.2.2 a+1 < H := by have := base_le A.2.2 a; omega
    have g := decrease d l r.back s w t
    rw [flip_span r.localRules b (late.1 (s.sub w.right)),
      flip_span r.localRules b (late.1 (s.sub w.left))] at g
    simp only [rises,index,decide_eq_true_iff,y,if_false]
    exact g

end
end Voronoi.LongGaps
