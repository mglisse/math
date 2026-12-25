import Voronoi.StarLayers.Freeze

/-!
# An exponential price in a polynomial of the number of layers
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

theorem count [LinearOrder ι] (h : Simple V) (q : Crossings V E W D) (u : W.card ≤ b)
    (l : 4*t < W.card) (pos : 0 < d)
    (test : ∀ F ⊆ E, ∀ I ⊆ W, t < I.card → ∀ A : Bool → α → Finset α, ∀ P,
      Fixed (copy V A) F I D P → Compression.ThinAt (copy V A) F d) :
    Compression.ThinAt V E (OrderedLayers.lossAt b d (2*b+1)) := by
  by_contra v
  obtain ⟨F,w,I,a,o,A,P,y,m⟩ := freeze h (few q u) u l (lt_of_not_ge v) pos
  exact m.not_ge (test F w I a o A P y)

end
end Voronoi.StarLayers
