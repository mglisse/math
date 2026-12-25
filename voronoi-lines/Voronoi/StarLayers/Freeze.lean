import Voronoi.StarLayers.Assign

/-!
# A dense subgraph with fixed comparisons at both roles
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

theorem freeze (h : Simple V) (q : Few V E W D p) (u : W.card ≤ b)
    (l : 4*t < W.card) (z : OrderedLayers.lossAt b d p * vertices V E < E.card)
    (pos : 0 < d) :
    ∃ F ⊆ E, ∃ I ⊆ W, t < I.card ∧ ∃ A : Bool → α → Finset α, ∃ P,
      Fixed (copy V A) F I D P ∧ d * vertices (copy V A) F < F.card := by
  obtain ⟨F,A,L,s,v⟩ := blocks q u z pos
  obtain ⟨I,w,r,j,m,f⟩ := matched L l
  exact ⟨F,s.sub,I,w,r,A,_,assign h s w m f,by rwa [copies_count (copies s)]⟩

variable [LinearOrder ι]

def Crossings (V : Bool → α → β) (E : Finset α) (W : Finset ι) (D : Bool → ι → α → ℕ) :=
  ∀ a e, e ∈ E → ∀ f, f ∈ E → e ≠ f → V a e = V a f → OrderedLayers.Once W (D a) e f

theorem few (u : Crossings V E W D) (v : W.card ≤ b) : Few V E W D (2*b+1) := by
  intro a _ S h
  refine ⟨OrderedLayers.ends W,(OrderedLayers.ends_card _).trans (by omega),?_⟩
  intro x l y m w
  exact (u _ _ (h.sub l) _ (h.sub m) (unequal w) (h.center l m)).listed

end
end Voronoi.StarLayers
