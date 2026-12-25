import Voronoi.StationRoots.Cells

/-!
# Placing normals in the fibers of the outer position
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

theorem position_of (A₀ : NormalRows.Scheme d M ξ K)
    (key : RadialKeys.Keys S P₀.size η B p) (t : Test S.M p h L n k G)
    (ranges : ∀ F (s : F ⊆ S.M), OneBand F P₀.size → F.Nonempty →
      ∃ D U T, (∀ i ∈ F, P₀.size i = D) ∧ TravelBoxes.Scope (S.within F s) U D T M ξ) :
    Realizes S.M (Guard.band S) StationLoans.Space h L
      (NormalRows.length A₀ h+n) (NormalRows.cost A₀ L h+k) (max K G) :=
  Test.refine (t.gap (le_max_right ..)) (A₀.sizes.one.trans (le_max_left ..))
    (NormalRows.pos A₀ h)
    (fun _ m => LocalBits.widen (inside A₀ key m h L ranges) (le_max_left ..))

end
end Voronoi.StationRoots
