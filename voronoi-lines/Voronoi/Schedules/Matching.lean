import Voronoi.Schedules.Copies

/-!
# Distinct neighbors and their projections
-/

namespace Voronoi.Schedules

open Finset
open scoped Classical
noncomputable section

variable {A F : Type} {m i j t : ℕ}
variable {p : Plan A F m}
variable [AddCommGroup A] {u v w : Copy A F} {z : A × F}

theorem left_type {A F : Type} {q : A → A → Equiv.Perm F} {u v w : A × F}
    (a : mates q u v) (b : mates q w v) (c : u.1 = w.1) : u = w := by
  refine Prod.ext c ?_
  unfold mates at a b
  rw [← a,← b,c]

theorem right_type {A F : Type} {q : A → A → Equiv.Perm F} {u v w : A × F}
    (a : mates q u v) (b : mates q u w) (c : v.1 = w.1) : v = w := by
  refine Prod.ext c ((q u.1 v.1).injective ?_)
  unfold mates at a b
  rw [a,c,b]

theorem left_inj (a : mates p.lift u v) (b : mates p.lift w v)
    (c : base u = base w) : u = w :=
  left_type a b (congrArg (Prod.fst (β:=F)) c)

theorem right_inj (a : mates p.lift u v) (b : mates p.lift u w)
    (c : base v = base w) : v = w :=
  right_type a b (congrArg (Prod.fst (β:=F)) c)

theorem different (a : mates p.lift u v) (b : mates p.lift w v) (n : u ≠ w) :
    word u (base v) ≠ word w (base v) := by
  rw [change_here a,change_here b]
  exact fun e => n (left_type a b (add_left_cancel e))

/-- If all these right copies lie on one branch of the traversal, each
word agrees with the branch until the first visit to its vertex. -/
def along (p : Plan A F m) (ξ : Words A F) (v : Copy A F) : Prop :=
  ∀ z, p.last z < p.first (base v) → word v z = ξ z

end
end Voronoi.Schedules
