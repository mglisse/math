import Voronoi.Schedules.Extra

/-!
# Three roles in an ordered list of distinct triples
-/

namespace Voronoi.OrderedTriples

open Finset Schedules
open scoped Classical
noncomputable section


/-- The sublist indexed by h has an element on each side of the cut at t. -/
def across {W D : Type} (T : Finset W) (f : W → ℕ) (t : ℕ) (h : D → W) :=
  ∃ i j, h i ∈ T ∧ h j ∈ T ∧ f (h i) < t ∧ t ≤ f (h j)

/-- An example of the given degree and size. The order can include gaps. -/
structure Example (X Y Z : Type) [Fintype X] [Fintype Y] [Fintype Z]
    (d N : ℕ) (T : Finset (X × Y × Z)) (f : X × Y × Z → ℕ) : Prop where
  left : Fintype.card X = N
  right : Fintype.card Y = N
  third : Fintype.card Z = N
  total : T.card = d * N^2
  ordered : Function.Injective f
  xy : ∀ x y, (univ.filter fun z => (x,y,z) ∈ T).card = d
  xz : ∀ x z, (univ.filter fun y => (x,y,z) ∈ T).card = d
  yz : ∀ y z, (univ.filter fun x => (x,y,z) ∈ T).card = d
  forest : ∀ t, (graph fun x y => across T f t (fun z => (x,y,z))).IsAcyclic
  stars : ∀ t x z z', across T f t (fun y => (x,y,z)) →
    across T f t (fun y => (x,y,z')) → z = z'
  single : ∀ t y z y' z', across T f t (fun x => (x,y,z)) →
    across T f t (fun x => (x,y',z')) → y = y' ∧ z = z'

theorem Example.acyclic {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {d N : ℕ} {T : Finset (X × Y × Z)} {f : X × Y × Z → ℕ} (e : Example X Y Z d N T f)
    (t : ℕ) :
    (graph fun x z => across T f t (fun y => (x,y,z))).IsAcyclic ∧
    (graph fun y z => across T f t (fun x => (x,y,z))).IsAcyclic :=
  ⟨(sparse_of_left (e.stars t)).acyclic,
    (sparse_of_left fun _ _ _ a b => (e.single t _ _ _ _ a b).2).acyclic⟩

end
end Voronoi.OrderedTriples
