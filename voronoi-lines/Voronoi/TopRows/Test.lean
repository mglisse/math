import Voronoi.TopRows.Read

/-!
# Testing the paths without a global origin
-/

namespace Voronoi.TopRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps SpatialTree NodeRings Endpoint NodeRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → S.label → S.label → ℝ} {r : Fin n → Z → ℝ}
variable {S₀ : Finset R3} {p : SpatialTree.Levels S₀}
variable {O₀ : Z → Node p} {X₀ P₁ : Fin (n+1) → Z → Node p}
variable {f : Z → S.label × S.label} {I₀ : Z → Finset S.label} {I₁ : Fin n → Z → Finset S.label}
variable {D₁ : Finset S.label → ℝ} {D₀ : ℕ} {P₂ : Z → Node p}

theorem geometric (c : 0 ≤ C) (k : 2 ≤ K) (pk : Spatial.Packing (R3 × ℝ) 32 D₀)
    (test : Test S D₁ w C K h L n J) (size : Fintype.card S.label ≤ 2^h) :
    PathGrid.PathTest (Record (p:=p) S D₁ w C) h L (TopPicks.length D₀ (n+1)) J (16*K) := by
  intro ι _ _ _ u A _ card data Z β _ g V R small copies seq obs
  have sz : LocalKeys.Size Z h := PlaneCopies.enough_of_card size card small
  obtain ⟨O,U,X,P,s,v,a⟩ := TopPicks.select pk (le_refl (TopPicks.length D₀ (n+1)))
    (by linarith only [k] : 1 < K) copies seq obs data
  obtain ⟨v,x,b⟩ := read (w:=w) (S:=S) c k s (StarTriples.from_tags copies) v a
  have f := test sz b
  rwa [ThinAt,Log.Cut.Overlap.Thin,Log.Cut.Overlap.mass,card_univ] at f

end
end Voronoi.TopRows
