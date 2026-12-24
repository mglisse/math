import Voronoi.Suffix.Network

/-!
# The geometric test on physical labels and repeated rows
-/

namespace Voronoi.Suffix

open Finset Timeline Endpoint Tickets Joint Lookup Relation
open scoped Classical
noncomputable section

variable {ι α β γ κ δ : Type} {i j k : ι} {u : ι → ℕ} {R P : ι → ι → Prop}
variable {s t L M h b C r D : ℕ} {a e : Bool} {o : Option Bool}

def axis : Role → Bool → Option Bool
  | none, a => some a
  | some e, a => if a then none else some e

def label (v : Vertex α γ) : α := Sum.elim Prod.snd Prod.fst v

namespace Board
variable (f : Board ι α β γ)

def link : Option Bool → ι → ι → Prop
  | none => f.far
  | some e => f.near e

theorem link_symm (a) : Symmetric (f.link a) := by
  cases a
  · exact f.far_symm
  exact f.near_symm _

theorem label_eq (o : Role) (a : Bool) (i : ι) :
    label (side a (f.ports o i)) = side a (f.trio.pair o i) := by
  rcases o with _|(_|_) <;> cases a <;> rfl

theorem axis_tree (u : ι → ℕ) (o : Role) (a : Bool) (i : ι) :
    f.rooms u (side a (f.ports o i)) = tree u (f.link_symm (axis o a)) := by
  rcases o with _|(_|_) <;> cases a <;> rfl

/-- Only one path from each occurrence to the vertex reference
is required. All paths are in the suffix of that occurrence. -/
structure Trial (u : ι → ℕ) (o : Role) (E : Finset (δ × δ)) (b L : ℕ)
    (n : δ × δ → β) (v : δ → α) (q : δ → ι) (x : Fin b → δ × δ → ι) : Prop where
  labels : ∀ k, ∀ e ∈ E, ∀ a, v (side a e) = side a (f.trio.pair o (x k e))
  copies : ∀ a y r, (E.filter fun e => side a e = y ∧ n e = r).card ≤ L
  used : ∀ k, ∀ e ∈ E, f.name o (x k e) = n e
  later : ∀ k l, k < l → ∀ e ∈ E, ∀ w ∈ E, u (x k e) < u (x l w)
  linked : ∀ k, ∀ e ∈ E, ∀ a, u (x k e) ≤ u (q (side a e)) ∧
    Path u (f.link (axis o a)) (u (x k e)) (x k e) (q (side a e))
  cell : ∀ k l, ∀ e ∈ E, ∀ w ∈ E, o ≠ none → e.2 = w.2 → f.cell (x k e) = f.cell (x l w)

def Test (u : ι → ℕ) (o : Role) (b L C : ℕ) :=
  ∀ ⦃δ : Type⦄ [Fintype δ] (E : Finset (δ × δ))
    (name : δ × δ → β) (v : δ → α) (q : δ → ι) (x : Fin b → δ × δ → ι),
    f.Trial u o E b L name v q x → Cheap E C

end Board

end
end Voronoi.Suffix
