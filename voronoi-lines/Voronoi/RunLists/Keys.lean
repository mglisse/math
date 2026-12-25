import Voronoi.RunLists.Times

/-!
# Two interleaved rows at a shared line force equality of names
-/

namespace Voronoi.RunLists

open Finset Timeline Tickets Branches CellLists Compression StarTriples Endpoint
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν Z : Type}
variable {I J : Finset ι} {i j : ι} {E W : Finset Z} {z u v : Z}
variable {p q r : ι → γ} {e : ι → α × α} {k : ι → κ} {R R' : ι → ι → Prop}
variable {x y : ι → τ} {w w' : γ → τ} {t : ι → ν}
variable {b n C D K L h m N F : ℕ}
variable {V : Bool → Z → β} {l : Z → α × α} {X : Fin b → Z → ι} {a : Bool}
variable {A : α × α → Finset ν} {P : α → Finset ν}

variable {f : Z → (α × α) × κ} [LinearOrder τ]

structure Trace (I : Finset ι) (x : ι → τ) (e : ι → α × α) (k : ι → κ)
    (X : Fin b → Z → ι) (V : Bool → Z → β) (f : Z → (α × α) × κ) : Prop where
  fixed : ∀ a u v, V a u = V a v → side a (f u).1 = side a (f v).1
  unique : ∀ a u v, V a u = V a v → f u = f v → u = v
  mem : ∀ i z, X i z ∈ I
  label : ∀ i z, e (X i z) = (f z).1
  key : ∀ i z, k (X i z) = (f z).2
  ord : LocalWindows.Ordered (fun i z => x (X i z)) V

namespace Trace

variable (s : Trace I x e k X V f)
include s

theorem same (run : Tickets.Unique I x e k b) (h : V a u = V a v) (g : (f u).1 = (f v).1) :
    u = v := by
  apply s.unique a _ _ h
  refine Prod.ext g (run (fun i => X i u) (fun i => X i v) (f u).1 _ _
    (fun i => ⟨s.mem i u,s.label i u,s.key i u⟩)
    (fun i => ⟨s.mem i v,(s.label i v).trans g.symm,s.key i v⟩) ?_)
  intro i j lt
  exact max_lt (lt_min (s.ord a i j lt u u rfl) (s.ord a i j lt u v h))
    (lt_min (s.ord a i j lt v u h.symm) (s.ord a i j lt v v rfl))

end Trace

end
end Voronoi.RunLists
