import Voronoi.CourseSeries.Price
import Voronoi.EqualBoxes.Apply

/-!
# All contacts in an enlarged box are close on the assigned scale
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

/-- Used on the marks with strict enlargement inside a single
fiber of the spatial position. -/
structure Box (S : Sample R3 (some d)) (w : Finset S.label → ℝ) (H : ℝ) : Prop where
  near : ∀ i ∈ S.M, ∀ x ∈ i, ∀ j ∈ S.M, ∀ y ∈ j, ∀ k ∈ S.M,
    H*dist (S.Q i x) (S.Q j y) ≤ w k
  small : ∀ i ∈ S.M, ∀ j ∈ S.M, H*S.d i ≤ w j

theorem narrow (pos : 0 < H) (ph : 0 < η) (error : 10*η*H ≤ 1)
    (key : RadialKeys.Keys S w η B p) (same : ∀ i ∈ S.M, ∀ j ∈ S.M, p i = p j)
    (short : ∀ i ∈ S.M, S.d i ≤ η*w i) : Box S w H := by
  have large {i} (m : i ∈ S.M) := (S.positive_d _ m).trans_le (key.high _ m)
  have sm (i) (m : i ∈ S.M) (k) (u : k ∈ S.M) : S.d i ≤ η*(2*w k) :=
    (short _ m).trans
      (mul_le_mul_of_nonneg_left (key.same _ m _ u (same _ m _ u)) ph.le)
  have pay (k) (u : k ∈ S.M) : H*(10*η*w k) ≤ w k := by
    linarith only [mul_le_mul_of_nonneg_right error (large u).le]
  refine ⟨?_,?_⟩
  · intro i m x a j l y v k u
    obtain ⟨x₀,p₀,y₀,q₀,t⟩ := key.witness _ m _ l (same _ m _ l)
    rw [norm_sub_rev,← dist_eq_norm] at t
    have d := t.trans (mul_le_mul_of_nonneg_left (key.same _ m _ u (same _ m _ u)) ph.le)
    have h : dist (S.Q i x) (S.Q i x₀) ≤ η*(2*w k) :=
      ((S.s.mark _ m).spread _ a _ p₀).trans (sm i m k u)
    have g : dist (S.Q j y₀) (S.Q j y) ≤ η*(2*w k) :=
      ((S.s.mark _ l).spread _ q₀ _ v).trans (sm j l k u)
    apply le_trans _ (pay _ u)
    apply mul_le_mul_of_nonneg_left _ pos.le
    linarith only [h,g,d,dist_triangle (S.Q i x) (S.Q i x₀) (S.Q j y),
      dist_triangle (S.Q i x₀) (S.Q j y₀) (S.Q j y),mul_pos ph (large u)]
  intro i m j l
  exact (mul_le_mul_of_nonneg_left (by linarith only [sm i m j l,mul_pos ph (large l)] :
    S.d i ≤ 10*η*w j) pos.le).trans (pay j l)

theorem box (cfg : Plan d b J c ε η R H) (key : RadialKeys.Keys S w η B p)
    (r : Breadth.Course S c ε η R w tag val φ)
    (same : ∀ i ∈ S.M, ∀ j ∈ S.M, p i = p j)
    (loan : ∀ i ∈ S.M, S.d i ≠ w i) : Box S w H := by
  exact narrow (by linarith only [cfg.high]) cfg.setup.ph cfg.error key same
    fun _ m => (r.kind _ m).resolve_left (loan _ m)

end
end Voronoi.CourseBand
