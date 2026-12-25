import Voronoi.Breadth.Course
import Voronoi.TurnStars.Graph

/-!
# Fixed parameters for the two uses of a diameter assignment
-/

namespace Voronoi.CourseRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps Breadth
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → ℝ} {tag : Breadth.Keys S q} {j₀ : Fin q}
variable {val : Breadth.Value S} {φ : Breadth.Scale}

/-- H controls the initial pairs, ε the use of the metric, and η
the precision of an assignment to an enlarged diameter. -/
structure Plan (d b J : ℕ) (c ε η R H : ℝ) : Prop where
  setup : Setup c ε η R
  high : 2 ≤ H
  use : 10 ≤ ε*H
  error : 10*η*H ≤ 1
  pos : 0 < b
  test : TurnStars.Test d b J c H c

theorem plan : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {c}, 0 < c → c ≤ c₀ →
    ∃ ε η R H, ∀ d, ∃ b J, Plan d b J c ε η R H := by
  obtain ⟨u,v,z⟩ := TurnStars.graph
  refine ⟨min u (1/1000),lt_min v (by norm_num),?_⟩
  intro c pc cap
  obtain ⟨s,t⟩ := le_min_iff.mp cap
  obtain ⟨G,h,q⟩ := z pc s pc
  obtain ⟨ε,η,R,cfg⟩ := Setup.make pc (by linarith only [t])
  let H := max G (10/ε)
  have r : G ≤ H := le_max_left ..
  have p : 0 < H := by linarith only [h,r]
  let η' := min η (1/(10*H))
  have g : Setup c ε η' R := ⟨pc,cfg.tiny,cfg.pe,cfg.small,lt_min cfg.ph (by positivity),
    by linarith only [show η' ≤ η from min_le_left ..,cfg.mesh],cfg.band⟩
  refine ⟨ε,η',R,H,?_⟩
  intro d
  obtain ⟨b,J,m,l⟩ := q d
  refine ⟨b,J,g,h.trans r,(div_le_iff₀' cfg.pe).mp (le_max_right ..),?_,m,?_⟩
  · have a : η' ≤ 1/(10*H) := min_le_right ..
    linarith only [(le_div_iff₀ (by positivity : 0 < 10*H)).mp a]
  intro S Z β E V L n T w g a many
  exact l ⟨a.toSeen,a.pos,a.high,a.short,a.cap,a.align,fun u _ m _ b e i j o =>
    (mul_le_mul_of_nonneg_right r dist_nonneg).trans (a.near u _ m _ b e i j o),a.step,a.clear⟩ many

end
end Voronoi.CourseRows
