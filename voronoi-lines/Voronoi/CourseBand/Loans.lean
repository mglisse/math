import Voronoi.CourseBand.Ordered

/-!
# Positions for marks with enlarged diameters
-/

namespace Voronoi.CourseBand

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps CourseRows LocalKeys Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → ℝ} {tag : Breadth.Keys S q} {j₀ : Fin q}
variable {val : Breadth.Value S} {φ : Breadth.Scale}
variable {p : Finset S.label → R3 × ℝ} {M₀ : Finset (Finset S.label)}
variable {D₀ : DiameterRows.Scheme d}

theorem sub (k : RadialKeys.Keys S w η B p) (s : M₀ ⊆ S.M) :
    RadialKeys.Keys (S.within M₀ s) w η B p :=
  ⟨k.large,fun _ m => k.high _ (s m),fun _ m => k.near _ (s m),fun _ m => k.height _ (s m),
    fun _ m _ l => k.gap _ (s m) _ (s l),fun _ m _ l => k.same _ (s m) _ (s l),
    fun _ m _ l => k.witness _ (s m) _ (s l)⟩

theorem assigned (cfg : Plan d b J c ε η R H) (key : RadialKeys.Keys S w η B p)
    (r : Breadth.Course S c ε η R w tag val φ)
    (tall : ∀ i ∈ S.M, S.d i ≤ S.r i) (s : M₀ ⊆ S.M)
    (same : ∀ i ∈ M₀, p i = p I) (loan : ∀ i ∈ M₀, S.d i ≠ w i) (h L : ℕ) :
    Realizes M₀ (Guard.band S) R3 h L (CourseRows.length q b) (CourseRows.cost q b J L) 8 := by
  have v := box cfg (sub key s) (r.sub s)
    (fun _ m _ u => (same _ m).trans (same _ u).symm) loan
  exact BandKeys.place (ordered cfg v (r.sub s) (fun _ l => tall _ (s l)) h L) le_rfl

end
end Voronoi.CourseBand
