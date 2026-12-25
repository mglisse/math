import Voronoi.CourseBand.Inside

/-!
# The refined position determines the original radius band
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

theorem position_of (cfg : Plan d b J c ε η R H) (key : RadialKeys.Keys S w η B p)
    (r : Breadth.Course S c ε η R w tag val φ)
    (v : EqualBoxes.Tall D₀ S) (tall : ∀ i ∈ S.M, S.d i ≤ S.r i)
    (t : Test S.M p h L n k G) :
    Realizes S.M (Guard.band S) EqualBoxes.Space h L (length D₀ q b+n)
      (cost D₀ q b J L+k) (gap D₀ G) := by
  have g : G ≤ gap D₀ G := le_max_right ..
  have l : 0 < length D₀ q b := Nat.add_pos_right _ (by decide)
  exact Test.refine (t.gap g) (by linarith only [big D₀ G]) l
    (fun I _ => inside cfg key r v tall I h L G)

end
end Voronoi.CourseBand
