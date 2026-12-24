import Voronoi.Suffix.Ports

/-!
# Only names in use are charged
-/

namespace Voronoi.Suffix

open Finset Timeline Endpoint Tickets Joint Lookup Relation
open scoped Classical
noncomputable section

variable {ι α β γ κ δ : Type} {i j k : ι} {u : ι → ℕ} {R P : ι → ι → Prop}
variable {s t L M h b C r D : ℕ} {a e : Bool} {o : Option Bool}

namespace Board
variable (f : Board ι α β γ) [Fintype ι] [Nonempty ι]

def tags := univ.biUnion fun o => univ.image (f.name o)

abbrev Row := ↥f.tags

def row (o : Role) (i : ι) : f.Row :=
  ⟨f.name o i,mem_biUnion.mpr ⟨o,mem_univ _,mem_image_of_mem _ (mem_univ _)⟩⟩

def sample (o : Role) (x : f.Row) := Classical.epsilon (fun i => f.row o i = x)

omit [Nonempty ι] in
theorem rows_equal : f.row o i = f.row o j ↔ f.name o i = f.name o j :=
  Subtype.ext_iff

theorem sample_eq (o : Role) (i : ι) :
    f.name o (f.sample o (f.row o i)) = f.name o i :=
  f.rows_equal.mp (Classical.epsilon_spec (p := fun j => f.row o j = f.row o i) ⟨_,rfl⟩)

def family (u : ι → ℕ) (o : Role) : Family u (Vertex α γ) f.Row where
  tree := f.rooms u
  row := f.row o
  port x := f.ports o (f.sample o x)
  path := by
    intro i j eq a t l k
    rw [f.ports_eq (f.sample_eq o i)]
    exact f.same (f.rows_equal.mp eq) a l k

theorem named :
    (f.family u o).row i = (f.family u o).row j ↔ f.name o i = f.name o j :=
  f.rows_equal

theorem vert (u : ι → ℕ) (o : Role) (a : Bool) (i : ι) :
    vertex (f.family u o) a i = side a (f.ports o i) :=
  congrArg (side a) (f.ports_eq (f.sample_eq o i))

theorem split (u : ι → ℕ) (e : Bool) :
    LastLeaf.Split (f.family u (some e)) outer := fun _ => ⟨rfl,rfl⟩

end Board

end
end Voronoi.Suffix
