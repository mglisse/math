import Voronoi.Strides.Range

/-!
# A prediction valid at every range of motion
-/

namespace Voronoi.Strides

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Stations
variable {b : Frame R3} {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}

namespace Range

variable (q : Range S i j x D R)
include q

/-- Only the later test against the obstacle uses the reduced radius.
The contact label and both normals are unchanged. -/
theorem signed (v : Probe S i x x (a i*S.d i) W) (g : Caps S b)
    (u : Costs (S.d i) (S.r i) R ‖(S.L x).residual W‖ ‖normal S i x-normal S j x‖) :
    99*‖normal S i x-normal S j x‖ ≤
      100*inner ℝ (normal S i x-normal S j x) (Angular.axes b (sense b ((S.L x).residual W))).e := by
  have p := self_link q.mem q.here
  have r := S.positive_r _ q.mem
  have d := S.positive_d _ q.mem
  have t := g.near _ q.mem _ q.here
  have l : ‖normal S i x-normal S j x‖ ≤ 1/1000000 := by
    linarith only [t,g.near _ q.later _ q.there,norm_sub_rev b.T (normal S j x),
      norm_sub_le_norm_sub_add_norm_sub (normal S i x) b.T (normal S j x)]
  have low := p.lower v.obs
  have h := u.shallow r (norm_nonneg _) l low (p.upper v.obs)
  have nx := g.direction _ q.mem _ q.here
  refine predict (normal_along g q.mem q.here q.later q.there) ?_
    (pos_of_mul_pos_right ((sq_pos_of_pos d).trans_le u.first) (by positivity)) ?_
  · have m := change nx ((S.L x).residual W)
    have n := change t ((S.L x).residual W)
    rw [real_inner_comm (S.L x).u,Site.residual_orth,abs_zero] at m
    rw [real_inner_comm (normal S i x)] at n
    unfold Stations.Along
    linarith only [m,n,h,norm_nonneg ((S.L x).residual W)]
  rw [inner_sub_left]
  exact u.price r q.positive low (q.later_bound v.obs)

theorem compare (v : Probe S i x x (a i*S.d i) W) (g : Caps S b)
    (m : Group S c J a t)
    (big : Large (S.r i) R (t i) ‖normal S i x-normal S j x‖) :
    Turn S i j x (Angular.axes b (sense b ((S.L x).residual W))) (t i) := by
  have cost := q.costs v m.toMeasurements big
  refine ⟨?_,cost.strong (pressure_identity m.toMeasurements q.mem)
    (mul_pos (m.pa _ q.mem) (S.positive_d _ q.mem)) (S.positive_r _ q.mem)
    (norm_nonneg _) (v.obs.narrow m q.mem q.here)⟩
  unfold Stations.value
  rw [← inner_sub_left]
  exact q.signed v g cost

end Range

/-- A single bit works for every later line contact, at any distance. -/
def Predicts (S : Sample R3 χ) (b : Frame R3) (t : Finset S.label → ℝ)
    (i : Finset S.label) (x : S.label) (e : Bool) : Prop :=
  ∀ ⦃j D R⦄, Range S i j x D R →
    Large (S.r i) R (t i) ‖normal S i x-normal S j x‖ →
    Turn S i j x (Angular.axes b e) (t i)

theorem signs (g : Group S c J a t) (small : 1000*c ≤ 1) (cap : Caps S b)
    (mi : i ∈ S.M) (mx : x ∈ i) : ∃ e, Predicts S b t i x e := by
  obtain ⟨W,f⟩ := Stations.probe g small mi x mi mx
  exact ⟨sense b ((S.L x).residual W),fun _ _ _ l => l.compare f cap g⟩

theorem Predicts.close (p : Predicts S b t i x e) (mi : i ∈ S.M) (mx : x ∈ i) :
    Returns.Predicts S b t i x e :=
  fun _ m h l => p ⟨mi,mx,m,h,le_rfl,l,rfl⟩

end
end Voronoi.Strides
