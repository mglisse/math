import Voronoi.CourseBand.Loans

/-!
# Two tests in a fiber of the spatial position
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

def length (D₀ : DiameterRows.Scheme d) (q b : ℕ) :=
  DiameterRows.length D₀ + CourseRows.length q b + 2

def cost (D₀ : DiameterRows.Scheme d) (q b J L : ℕ) :=
  DiameterRows.cost D₀ L + CourseRows.cost q b J L

def gap (D₀ : DiameterRows.Scheme d) (G : ℝ) := max (max D₀.K 8) G

theorem big (D₀ : DiameterRows.Scheme d) (G : ℝ) : 8 ≤ gap D₀ G :=
  le_trans (le_max_right ..) (le_max_left ..)

theorem inside (cfg : Plan d b J c ε η R H) (key : RadialKeys.Keys S w η B p)
    (r : Breadth.Course S c ε η R w tag val φ)
    (v : EqualBoxes.Tall D₀ S) (tall : ∀ i ∈ S.M, S.d i ≤ S.r i)
    (I : Finset S.label) (h L : ℕ) (G : ℝ) :
    Realizes (Overlay.fiber S.M p I) (Guard.band S) (ℝ × R3) h L (length D₀ q b)
      (cost D₀ q b J L) (gap D₀ G) := by
  apply LocalBits.partition (fun i => S.d i = w i) (by linarith only [big D₀ G])
    (Nat.add_pos_left (DiameterRows.pos D₀) _)
  intro F s u a
  letI : DecidableEq (R3 × ℝ) := fun _ _ => Classical.propDecidable _
  have sub : F ⊆ S.M := s.trans (filter_subset _ _)
  have f (i) (m : i ∈ F) : p i = p I := (mem_filter.mp (s m)).2
  rcases a with x|x
  · have g : D₀.K ≤ gap D₀ G := le_trans (le_max_left ..) (le_max_left ..)
    exact BandKeys.extend (LocalBits.widen (EqualBoxes.actual key v sub u f x h L) g)
      (Nat.le_add_right ..) (Nat.le_add_right ..)
  exact BandKeys.extend (LocalBits.widen (assigned cfg key r tall sub f x h L) (big D₀ G))
    (Nat.le_add_left ..) (Nat.le_add_left ..)

end
end Voronoi.CourseBand
