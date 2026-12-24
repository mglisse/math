import Voronoi.Cohesion.Initial
import Voronoi.Cohesion.Small

/-!
# Bounding the exceptions for one fixed comparison
-/

namespace Voronoi.Cohesion

open Finset Fast Homogeneous
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {m n h d b k i M r : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}

/-- One basis for all choices of continuation in a sequence of subdivisions. -/
structure Basis (V : Bool → α → β) (E : Finset α) (W : Finset ι)
    (D : ι → α → ℕ) (P : α → α → Prop) (k h M : ℕ) : Prop where
  agree : Agrees V E W D P
  safe : Safe V E W D (2*h+3) k h M

theorem Basis.layers (p : Basis V E W D P k h M) (sub : I ⊆ W) :
    Basis V E I D P k h M :=
  ⟨p.agree.keep (.id ..) sub,p.safe.sub sub Subset.rfl⟩

theorem Basis.witness (p : Basis V E W D P k h M) (t : n ≤ h)
    (l : Arm V E P e a n f) (r : Arm V E P e (!a) (n+1) g)
    (u : I ⊆ W) (s : k < I.card) : ∃ j ∈ I, D j f < D j g ∧ D j e ≤ M := by
  obtain ⟨S,sub,y,b,c⟩ := small l r t
  obtain ⟨j,w,q⟩ := p.safe S sub y I u s
  exact ⟨j,w,q.clear.arms t (read_order p.agree sub (u w) b)
    (read_order p.agree sub (u w) c),q.cap b.root⟩

theorem Basis.exceptions (p : Basis V E W D P k h M) (t : n ≤ h)
    (l : Arm V E P e a n f) (r : Arm V E P e (!a) (n+1) g) :
    (W.filter (fun i => ¬(D i f < D i g ∧ D i e ≤ M))).card ≤ k := by
  refine le_of_not_gt fun h => ?_
  obtain ⟨_,w,z⟩ := p.witness t l r (filter_subset ..) h
  exact (mem_filter.mp w).2 z

end
end Voronoi.Cohesion
