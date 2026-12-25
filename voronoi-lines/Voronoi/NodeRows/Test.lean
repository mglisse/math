import Voronoi.NodeRows.Named

/-!
# A test for an arbitrary assignment of scales on paths
-/

namespace Voronoi.NodeRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps SpatialTree NodeRings Endpoint
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → S.label → S.label → ℝ} {r : Fin n → Z → ℝ}
variable {γ : Type} {name : S.label → S.label → γ} {π₀ : γ → S.label}
variable {S₀ : Finset R3} {p : SpatialTree.Levels S₀}
variable {O₀ : Z → Node p} {X₀ : Fin (n+1) → Z → Node p}
variable {f : Z → S.label × S.label} {I₀ : Z → Finset S.label} {I₁ : Fin n → Z → Finset S.label}

theorem geometric [Fintype γ] [LinearOrder γ] (c : 0 ≤ C) (k : 2 ≤ K)
    (test : Test S name w C K h L n J) (size : Fintype.card γ ≤ 2^h) :
    PathGrid.Test (Allowed (p:=p) S w C π₀ name) h L (n+1) J (16*K) := by
  intro ι _ _ _ u A card data Z β _ g V R small copies seq obs
  have sz : LocalKeys.Size Z h := PlaneCopies.enough_of_card size card small
  obtain ⟨O,X,s,v,a⟩ := NodeRings.choose (u:=u) (by linarith only [k] : 1 ≤ K)
    copies seq obs data
  have f := reduce c k test sz copies s v a
  rwa [ThinAt,Log.Cut.Overlap.Thin,Log.Cut.Overlap.mass,card_univ] at f

end
end Voronoi.NodeRows
