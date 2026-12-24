import Voronoi.Joint.Reverse
import Voronoi.Recursive.Density
import Voronoi.Recursive.Costs

/-!
# Rows, vertex orders and the graph test
-/

namespace Voronoi.Joint

open Finset Timeline Endpoint Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h : ℕ}
variable {u : ι → ℕ} {i j w : ι}

/-- A family with one row per mark. The two ports of a row
can be arbitrary vertices. The same ports can support many rows. -/
structure Family (u : ι → ℕ) (α β : Type) where
  tree : α → Tree u
  row : ι → β
  port : β → α × α
  path : ∀ ⦃i j⦄, row i = row j → ∀ a, ∀ t ≤ u i, t ≤ u j →
    (tree (side a (port (row i)))).room t i =
      (tree (side a (port (row i)))).room t j

namespace Family

variable (f : Family u α β)

def Linked (v : α) (i j : ι) :=
  u i ≤ u j ∧ (f.tree v).room (u i) i = (f.tree v).room (u i) j

theorem together (a : Bool) (x : f.row i = f.row j) (l : u i ≤ u j) :
    f.Linked (side a (f.port (f.row i))) i j :=
  ⟨l,f.path x a _ le_rfl l⟩

/-- A copy has one reference mark. Edges have one observation in
each of b common successive time intervals. The reference stays in
the room of the observations for as long as they remain present. -/
structure Trial (E : Finset (γ × γ)) (b L : ℕ) (name : γ × γ → β)
    (v : γ → α) (q : γ → ι) (x : Fin b → γ × γ → ι) : Prop where
  ports : ∀ e ∈ E, ∀ a, v (side a e) = side a (f.port (name e))
  copies : ∀ a y r, (E.filter fun e => side a e = y ∧ name e = r).card ≤ L
  used : ∀ k, ∀ e ∈ E, f.row (x k e) = name e
  later : ∀ k l, k < l → ∀ e ∈ E, ∀ w ∈ E, u (x k e) < u (x l w)
  linked : ∀ k, ∀ e ∈ E, ∀ a, f.Linked (v (side a e)) (x k e) (q (side a e))

def Test (b L C : ℕ) :=
  ∀ ⦃γ : Type⦄ [Fintype γ] (E : Finset (γ × γ))
    (name : γ × γ → β) (v : γ → α) (q : γ → ι) (x : Fin b → γ × γ → ι),
    f.Trial E b L name v q x → Cheap E C

variable [Fintype ι] [LinearOrder ι]

def coord (d : α → Bool) (v : α) := (f.tree v).pos (d v)

/-- An event between any two selections on the same row, in each order. -/
structure Select (d : α → Bool) (A : β → Finset ι) (P : α → Finset ι) : Prop where
  used : ∀ r, ∀ i ∈ A r, f.row i = r
  unique : ∀ r, Set.InjOn u ↑(A r)
  due : ∀ r a, ∀ i ∈ A r, ∀ j ∈ A r, u i < u j →
    let v := side a (f.port r)
    ∃ k ∈ P v, f.coord d v i ≤ f.coord d v k ∧ f.coord d v k ≤ f.coord d v j

theorem increasing (d : α → Bool) (a : Bool) (x : f.row i = f.row j) (l : u i < u j) :
    let v := side a (f.port (f.row i))
    f.coord d v i < f.coord d v j :=
  (f.tree _).precedes _ l (f.path x a _ le_rfl l.le)

end Family

end
end Voronoi.Joint
