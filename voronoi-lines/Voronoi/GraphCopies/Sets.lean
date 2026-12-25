import Voronoi.GraphCopies.Colors

/-!
# The assigned mark depends on the edge, including the copies
-/

namespace Voronoi.GraphCopies

open Finset Endpoint StarTriples Compression OffsetOrder
open scoped Classical
noncomputable section

variable {Z α β γ : Type} {E H : Finset Z} {V : Bool → Z → β} {l : Z → α × α}
variable {L n m k b J : ℕ} {a : Bool} {e x y z u v : Z} {j : β}
variable {F : Z → γ}

abbrev Pair (Z : Type) := (Bool × Z) × (Bool × Z)

variable [Inhabited γ]

def data (V : Bool → Z → β) (E : Finset Z) (F : Z → γ) (p : Pair Z) : γ :=
  if h : ∃ x ∈ E, edge V E x = p then F h.choose else default

def assign (V : Bool → Z → β) (E : Finset Z) (F : Z → γ) (p : Pair Z) : γ :=
  if p.1.1 then data V E F p.swap else data V E F p

theorem swap (F : Z → γ) {y : Pair Z} (m : y ∈ graph V E) :
    assign V E F y.swap = assign V E F y := by
  obtain ⟨e,_,rfl⟩ := mem_image.mp m
  rfl

theorem read (F : Z → γ) (p : Bounded V l E L) (s : Simple V l E) (m : x ∈ E) :
    assign V E F (edge V E x) = F x := by
  have h : ∃ y ∈ E, edge V E y = edge V E x := ⟨x,m,rfl⟩
  change data V E F (edge V E x) = F x
  rw [data,dif_pos h]
  exact congrArg F (injective p s h.choose_spec.1 m h.choose_spec.2)

end
end Voronoi.GraphCopies
