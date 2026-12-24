import Voronoi.Overlap.Peel

/-!
# Sequences of integers on a bipartite graph

Edges have type α. The two maps V a give the endpoints. The value
p a i e is entry i at the endpoint in role a of edge e. Comparisons
of incident edges are written P e f, with the smaller edge first.
Only the edges in the test set S need to satisfy the rules.
-/

namespace Voronoi.Compression

open Finset Log Log.Cut Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {P : α → α → Prop} {a : Bool} {e f g x y z : α}

abbrev Track (α : Type) := Bool → ℕ → α → ℕ

/-- A walk of three edges in increasing order starting at V a e.
Its other vertices are V (!a) e, V a f and V (!a) g. -/
structure Turn (V : Bool → α → β) (S : Finset α) (P : α → α → Prop)
    (a : Bool) (e f g : α) : Prop where
  first : e ∈ S
  middle : f ∈ S
  last : g ∈ S
  one : V (!a) e = V (!a) f
  two : V a f = V a g
  rise : P e f
  finish : P f g

def rev (P : α → α → Prop) (e f : α) := P f e

theorem Turn.rev (u : Turn V S P a e f g) : Turn V S (rev P) (!a) g f e :=
  ⟨u.last,u.middle,u.first,by simpa using u.two.symm,u.one.symm,u.finish,u.rise⟩

/-- Indices run from zero through h. -/
structure Rules (V : Bool → α → β) (S : Finset α) (P : α → α → Prop)
    (p : Track α) (h M : ℕ) : Prop where
  cap : ∀ ⦃e⦄, e ∈ S → ∀ a i, i ≤ h → p a i e ≤ M
  same : ∀ ⦃e f⦄, e ∈ S → f ∈ S → ∀ a, V a e = V a f → ∀ i, i ≤ h → p a i e = p a i f
  grow : ∀ ⦃e⦄, e ∈ S → ∀ a i, i < h → p a i e < p a (i+1) e
  interlace : ∀ ⦃e⦄, e ∈ S → ∀ a i, i < h → p a i e < p (!a) (i+1) e
  order : ∀ ⦃e f⦄, e ∈ S → f ∈ S → ∀ a, V (!a) e = V (!a) f →
    P e f → ∀ i, i ≤ h → p a i e < p a i f
  cross : ∀ ⦃a e f g⦄, Turn V S P a e f g → ∀ i, i < h → p a (i+1) e < p (!a) i g

variable {p q : Track α}

theorem Rules.sub (s : Rules V S P p h M) (l : T ⊆ S) : Rules V T P p h M :=
  ⟨fun _ a => s.cap (l a),fun _ _ a b => s.same (l a) (l b),fun _ a => s.grow (l a),
    fun _ a => s.interlace (l a),fun _ _ a b => s.order (l a) (l b),
    fun _ _ _ _ u => s.cross
      ⟨l u.first,l u.middle,l u.last,u.one,u.two,u.rise,u.finish⟩⟩

end
end Voronoi.Compression
