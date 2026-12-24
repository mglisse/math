import Voronoi.Suffix.Paths

/-!
# The three kinds of links and the two uses of a far vertex
-/

namespace Voronoi.Suffix

open Finset Timeline Endpoint Tickets Joint Lookup Relation
open scoped Classical
noncomputable section

variable {ι α β γ κ δ : Type} {i j k : ι} {u : ι → ℕ} {R P : ι → ι → Prop}
variable {s t L M h b C r D : ℕ} {a e : Bool} {o : Option Bool}

abbrev Role := Option Bool
abbrev Vertex (α γ : Type) := (Bool × α) ⊕ (α × γ)

/-- The short name specifies a short row in the first count and
a short key in the second count. -/
structure Board (ι α β γ : Type) where
  trio : Trio ι α
  cell : ι → γ
  name : Role → ι → β
  scalar : Bool
  know : ∀ ⦃o i j⦄, name o i = name o j → trio.pair o i = trio.pair o j
  coarse : ∀ ⦃e i j⦄, name (some e) i = name (some e) j → cell i = cell j

namespace Board
variable (f : Board ι α β γ)

def near (e : Bool) (i j : ι) :=
  f.name none i = f.name none j ∨ f.name (some e) i = f.name (some e) j

def far (i j : ι) :=
  f.scalar = true ∨ ∃ e, f.name (some e) i = f.name (some e) j

theorem near_symm (e : Bool) : Symmetric (f.near e) := by
  rintro i j (x|x)
  · exact .inl x.symm
  exact .inr x.symm

theorem far_symm : Symmetric f.far := by
  rintro i j (x|⟨b,x⟩)
  · exact .inl x
  exact .inr ⟨b,x.symm⟩

theorem here (h : f.near e i j) :
    f.trio.atEnd e i = f.trio.atEnd e j := by
  rcases h with l|l
  · have x : f.trio.short i = f.trio.short j := f.know l
    cases e
    · exact congrArg Prod.fst x
    exact congrArg Prod.snd x
  exact congrArg Prod.fst (f.know l)

theorem present (h : Path u (f.near e) t i j) :
    f.trio.atEnd e i = f.trio.atEnd e j := fixed h (fun _ _ _ _ x => f.here x)

/-- A single room at the far label for the scalar clock.
For the accuracy clock use both long rows to generate links. -/
def rooms (u : ι → ℕ) (v : Vertex α γ) : Tree u :=
  match v with
  | .inl (e,_) => tree u (f.near_symm e)
  | .inr _ => tree u f.far_symm

end Board

end
end Voronoi.Suffix
