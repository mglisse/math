import Voronoi.CourseBand.Contacts
import Voronoi.BandKeys.Place

/-!
# A radius band order in one box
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

theorem nearby (cfg : Plan d b J c ε η R H) (u : Box S w H) (p : Seen T V E L) :
    CourseRows.Nearby T V E L w H := by
  refine ⟨p,by linarith only [cfg.high],?_,?_,?_⟩
  · intro a e m z l _ i j o
    have r := p.outer _ m i
    have t := p.core _ l
    have s : T.label z o ∈ T.C z := by
      cases o
      · exact t.left
      exact t.right
    exact u.near _ r.mem _ r.left _ t.mem _ s _ (p.outer _ m j).mem
  · intro a e m z l _ i j
    have r := p.outer _ l j
    have t := p.core _ l
    exact u.near _ r.mem _ r.left _ t.mem _ t.left _ (p.outer _ m i).mem
  exact fun _ _ m _ l _ j => u.small _ (p.core _ l).mem _ (p.outer _ m j).mem

theorem ordered (cfg : Plan d b J c ε η R H) (u : Box S w H)
    (r : Breadth.Course S c ε η R w tag val φ) (tall : ∀ i ∈ S.M, S.d i ≤ S.r i)
    (h L : ℕ) :
    BandKeys.Test S.M (Guard.band S) h L (CourseRows.length q b) (CourseRows.cost q b J L) := by
  intro Z β _ V E T _ p s
  apply CourseRows.graph cfg (nearby cfg u (TurnKeys.seen p)) r tall _ le_rfl
  intro a e m z l eq i j lt
  exact .inl (r.bands _ (p.next m i) _ (p.next l j) (s _ _ m _ l eq i j lt))

end
end Voronoi.CourseBand
