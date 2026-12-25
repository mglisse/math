import Voronoi.StarLayers.Copies

/-!
# Simultaneously fixing the two orders on the selected subgraph
-/

namespace Voronoi.StarLayers

open Finset Fast Homogeneous Cohesion
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {D : Bool → ι → α → ℕ}
variable {m n h d b k i M r p t : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}
variable {A : Bool → α → Finset α} {L : Bool → Finset ι}

theorem assign (h : Simple V) (s : Split V E F (pattern D) W A L)
    (u : I ⊆ W) (l : j ∈ I) (t : ∀ i ∈ I, ∀ a, i ∈ L a ↔ j ∈ L a) :
    Fixed (copy V A) F I D (earlierAt V D j) := by
  refine ⟨tournament ..,?_⟩
  intro i o e f a m n x v
  exact mask s u l t o m n (congrArg Prod.snd x) (first h (base x) v)

theorem Fixed.sub (u : Fixed U F I D P) (w : G ⊆ F) (l : J ⊆ I) :
    Fixed U G J D P :=
  ⟨u.tournament,fun _ t _ _ _ a b => u.agree (l t) (w a) (w b)⟩

end
end Voronoi.StarLayers
