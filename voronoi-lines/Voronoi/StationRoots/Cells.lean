import Voronoi.StationLoans.Price
import Voronoi.TravelBoxes.Inner
import Voronoi.Stations.Pieces

/-!
# Equal outer positions for the roots
-/

namespace Voronoi.StationRoots

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps LocalKeys Tier Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {P' : Angles (some d)} {A₀ : NormalRows.Scheme d M ξ K}
variable {P₀ : Stations.Data S.label} {p : Finset S.label → R3 × ℝ}
variable {M₀ F₀ : Finset (Finset S.label)}
variable {a₀ t₀ g₀ : Finset S.label → ℝ} {root : Finset S.label → Finset S.label}

def Roots (M ξ c ε η R : ℝ) (S : Sample R3 (some d)) :=
  ∃ P₀, Stations.Plan S c ε η R P₀ ∧
    ∀ I (h : I ⊆ S.M), OneBand I P₀.size → I.Nonempty →
      ∃ D U T, (∀ i ∈ I, P₀.size i = D) ∧ TravelBoxes.Scope (S.within I h) U D T M ξ

theorem band (key : RadialKeys.Keys S P₀.size η B p) (m : I ∈ S.M) :
    OneBand (Overlay.fiber S.M p I) P₀.size ∧ (Overlay.fiber S.M p I).Nonempty := by
  letI : DecidableEq (R3 × ℝ) := fun _ _ => Classical.propDecidable _
  have x : (Overlay.fiber S.M p I).Nonempty := ⟨I,mem_filter.mpr ⟨m,rfl⟩⟩
  obtain ⟨i,u,l⟩ := exists_min_image _ P₀.size x
  obtain ⟨v,e⟩ := mem_filter.mp u
  refine ⟨⟨_,(S.positive_d _ v).trans_le (key.high _ v),fun j w =>
    ⟨l _ w,key.same _ (mem_filter.mp w).1 _ v ((mem_filter.mp w).2.trans e.symm)⟩⟩,x⟩

theorem inside (A₀ : NormalRows.Scheme d M ξ K)
    (key : RadialKeys.Keys S P₀.size η B p) (m : I ∈ S.M) (h L : ℕ)
    (ranges : ∀ F (s : F ⊆ S.M), OneBand F P₀.size → F.Nonempty →
      ∃ D U T, (∀ i ∈ F, P₀.size i = D) ∧ TravelBoxes.Scope (S.within F s) U D T M ξ) :
    Realizes (Overlay.fiber S.M p I) (Guard.band S) R3 h L
      (NormalRows.length A₀ h) (NormalRows.cost A₀ L h) K := by
  letI : DecidableEq (R3 × ℝ) := fun _ _ => Classical.propDecidable _
  have sub : Overlay.fiber S.M p I ⊆ S.M := filter_subset _ _
  obtain ⟨q,r⟩ := band key m
  obtain ⟨D,U,T,v,w⟩ := ranges _ sub q r
  apply TravelBoxes.inner_test A₀ w h L (O:=(p I).1)
  intro j u x f
  rw [← v j u,← (mem_filter.mp u).2]
  exact key.near _ (sub u) _ f

end
end Voronoi.StationRoots
