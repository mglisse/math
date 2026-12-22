import Voronoi.Switches.Repeat
import Voronoi.Arbitrary.Isolated
import Voronoi.GenericLines

/-!
# Counting points and distinct label sets after passing to affine lines
-/

namespace Voronoi.Switches

open Exponent Exponent.Nearest Arbitrary Cubics Set Filter
open scoped Classical Topology RealInnerProductSpace
noncomputable section

variable {α β : Type} {m n r : ℕ} {a b c d t u v w x y z R ε : ℝ}
variable {L B : β → Site R3} {S T : Finset β} {p q : R3}
variable {P : α → Polynomial ℝ} {i k l : α} {j : Fin m}

variable [Fintype β]

def vertexSet (L : β → Site R3) := {p : R3 | (winners L p).card = 4}

theorem vertices (g : Generic L) :
    (vertexSet L).Finite ∧ (vertexSet L).ncard ≤ (features L).ncard := by
  let c (p : R3) : Cell L :=
    ⟨(winners L p, component L (winners L p) p),p,exact_winners _ _,rfl⟩
  have inside (p) : p ∈ (c p).part := (exact_winners _ _).mem
  have inj : InjOn c (vertexSet L) := by
    intro x hx y _ e
    exact Cell.generic_four (C:=c x) g hx (by rw [e]; exact inside y) (inside x)
  have f := Set.finite_univ (α:=Cell L)
  have u : MapsTo c (vertexSet L) Set.univ := fun _ _ => trivial
  refine ⟨f.of_injOn u inj,?_⟩
  rw [card_features]
  simpa only [ncard_univ,Nat.card_eq_fintype_card] using
    ncard_le_ncard_of_injOn c u inj f

variable {V : Finset (AffineSubspace ℝ R3)}
  {f : β → AffineSubspace ℝ R3}

theorem count_sets {A : Finset (Finset β)} (t : ℕ)
    (inj : Function.Injective f)
    (near : ∀ p : R3, nearestLines V p = f '' (winners L p : Set β))
    (ok : ∀ T ∈ A, T.card = t ∧ ∃ q, Exact L T q) :
    A.card ≤ {S : Set (AffineSubspace ℝ R3) | S.ncard = t ∧ ∃ q, nearestLines V q = S}.ncard := by
  let m (T : Finset β) := f '' (T : Set β)
  rw [← ncard_coe_finset A]
  refine Set.ncard_le_ncard_of_injOn m ?_ (fun _ _ _ _ e =>
    Finset.coe_injective ((Set.image_injective.mpr inj) e)) ?_
  · intro T h
    obtain ⟨n,q,ex⟩ := ok _ h
    change (f '' (T : Set β)).ncard = t ∧ _
    rw [Set.ncard_image_of_injective _ inj,ncard_coe_finset,n]
    exact ⟨rfl,q,by rw [near,(exact_winners _ _).unique ex]⟩
  · apply V.finite_toSet.powerset.subset
    rintro S ⟨_,q,rfl⟩
    exact fun _ h => h.1

variable [Fintype α] {W : Word P r} (G : Grid W m)

theorem Grid.points :
    m*r ≤ (vertexSet G.L).ncard := by
  have ne : Set.range G.vertex ⊆ vertexSet G.L := by
    rintro _ ⟨u,rfl⟩
    change (winners G.L (G.vertex u)).card = 4
    rw [(exact_winners _ _).unique (G.win u)]
    exact quad_card (G.diff u)
  have h := Set.ncard_le_ncard ne (vertices G.generic).1
  simpa [ncard_range_of_injective G.injective,Nat.card_eq_fintype_card,Index] using h

end
end Voronoi.Switches
