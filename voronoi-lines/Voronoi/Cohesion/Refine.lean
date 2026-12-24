import Voronoi.Cohesion.Order

/-!
# Passing tests to a graph with split vertices
-/

namespace Voronoi.Cohesion

open Finset Fast Homogeneous
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {m n h d b k i M r : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}

structure Refines (V : Bool → α → β) (E : Finset α)
    (U : Bool → α → γ) (F : Finset α) : Prop where
  sub : F ⊆ E
  same : ∀ ⦃e f a⦄, e ∈ F → f ∈ F → U a e = U a f → V a e = V a f

theorem Refines.id (V : Bool → α → β) (E : Finset α) : Refines V E V E :=
  ⟨Subset.rfl,fun _ _ _ _ _ h => h⟩

theorem Refines.trans {δ : Type} {Z : Bool → α → δ}
    (p : Refines V E U F) (q : Refines U F Z G) : Refines V E Z G :=
  ⟨q.sub.trans p.sub,fun _ _ _ a b t => p.same (q.sub a) (q.sub b) (q.same a b t)⟩

theorem Refines.restrict (p : Refines V E U F) (s : G ⊆ F) : Refines V E U G :=
  ⟨s.trans p.sub,fun _ _ _ a b => p.same (s a) (s b)⟩

theorem copies {A : Bool → α → Finset α} {L : Bool → Finset ι}
    {B : Bool → ι → α → α → Prop} (p : Split V E F B W A L) :
    Refines V E A F := ⟨p.sub,fun _ _ _ a b t => p.agree a b t⟩

theorem Refines.arm (p : Refines V E U F) (r : Arm U F P e a n f) : Arm V E P e a n f := by
  induction r with
  | start m => exact .start (p.sub m)
  | step m x l t ih => exact .step (p.sub m) (p.same m t.root x) l ih

theorem Refines.keep (p : Refines V E U F) (l : I ⊆ W)
    (s : Safe V E W D m k h M) : Safe U F I D m k h M := by
  intro T sub size J u a
  obtain ⟨i,t,q⟩ := s T (sub.trans p.sub) size J (u.trans l) a
  have b : Refines V T U T :=
    ⟨Subset.rfl,fun _ _ _ v w => p.same (sub v) (sub w)⟩
  exact ⟨i,t,q.cap,fun _ _ _ v w x => q.adjacent v w (b.same v w x),
    fun _ _ _ _ _ y z j => q.arms y (b.arm z) (b.arm j)⟩

theorem Agrees.keep (g : Agrees V E W D P) (p : Refines V E U F)
    (l : I ⊆ W) : Agrees U F I D P :=
  ⟨g.strict.sub p.sub,g.total,fun _ j _ _ _ a b x =>
    g.order (l j) (p.sub a) (p.sub b) (p.same a b x)⟩

end
end Voronoi.Cohesion
