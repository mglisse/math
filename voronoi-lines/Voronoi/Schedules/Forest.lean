import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Bipartite graphs with no nonempty subgraph of minimum degree two
-/

namespace Voronoi.Schedules

open Finset
open scoped Classical
noncomputable section

variable {X Y Z W : Type} {E : X → Y → Prop} {S : Finset X} {T : Finset Y}

/-- Two different members of a set satisfy a predicate. -/
def Two (S : Finset X) (p : X → Prop) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ p x ∧ p y

/-- This convenient form of acyclicity implies Mathlib's IsAcyclic in Graph.lean. -/
def Forest (E : X → Y → Prop) : Prop :=
  ∀ (S : Finset X) (T : Finset Y), T.Nonempty → (∀ x ∈ S, Two T (E x)) →
    (∀ y ∈ T, Two S (fun x => E x y)) → False

theorem Two.mono {p q : X → Prop} (d : Two S p) (h : ∀ x ∈ S, p x → q x) : Two S q := by
  obtain ⟨x,a,y,b,v,l,r⟩ := d
  exact ⟨x,a,y,b,v,h x a l,h y b r⟩

theorem Two.image {p : X → Prop} {q : Y → Prop} {f : X → Y}
    (d : Two S p) (h : ∀ x ∈ S, p x → f x ∈ T ∧ q (f x))
    (inj : ∀ x ∈ S, ∀ y ∈ S, p x → p y → f x = f y → x = y) : Two T q := by
  obtain ⟨x,a,y,b,v,l,r⟩ := d
  exact ⟨_,(h x a l).1,_,(h y b r).1,fun e => v (inj x a y b l r e),
    (h x a l).2,(h y b r).2⟩

theorem Forest.mono {F : X → Y → Prop} (h : Forest E) (i : ∀ x y, F x y → E x y) :
    Forest F :=
  fun A B p l r => h A B p (fun x m => (l x m).mono fun y _ => i x y)
    (fun y m => (r y m).mono fun x _ => i x y)

theorem sparse_of_left (h : ∀ x y z, E x y → E x z → y = z) : Forest E := by
  intro A B n l r
  obtain ⟨y,b⟩ := n
  obtain ⟨x,a,_⟩ := r y b
  obtain ⟨_,_,_,_,v,s,t⟩ := l x a
  exact v (h _ _ _ s t)

theorem degree_two {p : X → Prop} :
    Two S p ↔ 1 < (S.filter p).card := by
  rw [Finset.one_lt_card]
  simp only [mem_filter]
  constructor
  · rintro ⟨x,a,y,b,v,p,q⟩
    exact ⟨x,⟨a,p⟩,y,⟨b,q⟩,v⟩
  · rintro ⟨x,⟨a,p⟩,y,⟨b,q⟩,v⟩
    exact ⟨x,a,y,b,v,p,q⟩

def size (E : X → Y → Prop) (S : Finset X) (T : Finset Y) :=
  ∑ x ∈ S, (T.filter (E x)).card

theorem reverse_size (E : X → Y → Prop) (S : Finset X) (T : Finset Y) :
    size E S T = size (flip E) T S := by
  simp only [size,card_filter,flip]
  rw [sum_comm]

end
end Voronoi.Schedules
