import Voronoi.Stations.Sign
import Voronoi.Stations.Advance

/-!
# A comparison when the common contact stays close
-/

namespace Voronoi.Stations

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {b : Frame R3} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}

/-- The extra length `E` will be the pressure of the root for roots,
the diameter of the root for all other marks. -/
structure Turn (S : Sample R3 χ) (i j : Finset S.label) (x : S.label)
    (b : Frame R3) (E : ℝ) : Prop where
  angle : 99*‖normal S i x-normal S j x‖ ≤ 100*(value S b i x-value S b j x)
  amount : E ≤ 50*S.r i*‖normal S i x-normal S j x‖

theorem normal_along (g : Caps S b) (mi : i ∈ S.M) (mx : x ∈ i) (mj : j ∈ S.M)
    (h : x ∈ j) : Along b (normal S i x-normal S j x) := by
  refine along (norm_normal mi mx) (norm_normal mj h) (g.near _ mi _ mx) (g.near _ mj _ h)
    (g.direction _ mi _ mx) ?_
  rw [inner_sub_right,normal_orth,normal_orth,sub_zero,abs_zero,mul_zero]
  exact norm_nonneg _

namespace Link
variable (p : Link S i k x z) (v : Probe S k z x (a k*S.d k) W)
include p v

theorem signed_at (g : Caps S b) (mj : j ∈ S.M) (h : x ∈ j)
    (diam : S.d k ≤ D) (small : 10*‖S.Q j x-S.Q i x‖ ≤ D)
    (u : Costs D (S.r i) (S.r j) ‖(S.L x).residual W‖ ‖normal S i x-normal S j x‖) :
    99*‖normal S i x-normal S j x‖ ≤
      100*inner ℝ (normal S i x-normal S j x) (Angular.axes b (sense b ((S.L x).residual W))).e := by
  have r := S.positive_r _ p.mem
  have d := (S.positive_d _ p.root).trans_le diam
  have sqd := pow_le_pow_left₀ (S.positive_d _ p.root).le diam 2
  have t := g.near _ p.mem _ p.here
  have l : ‖normal S i x-normal S j x‖ ≤ 1/1000000 := by
    linarith only [t,g.near _ mj _ h,norm_sub_rev b.T (normal S j x),
      norm_sub_le_norm_sub_add_norm_sub (normal S i x) b.T (normal S j x)]
  have low := (neg_le_neg sqd).trans (p.lower v.obs)
  have a := u.shallow r (norm_nonneg _) l low
    ((p.upper v.obs).trans (mul_le_mul_of_nonneg_left sqd (by norm_num)))
  have nx := g.direction _ p.mem _ p.here
  refine predict (normal_along g p.mem p.here mj h) ?_
    (pos_of_mul_pos_right ((sq_pos_of_pos d).trans_le u.first) (by positivity)) ?_
  · have m := change nx ((S.L x).residual W)
    have n := change t ((S.L x).residual W)
    rw [real_inner_comm (S.L x).u,Site.residual_orth,abs_zero] at m
    rw [real_inner_comm (normal S i x)] at n
    unfold Along
    linarith only [m,n,a,norm_nonneg ((S.L x).residual W)]
  rw [inner_sub_left]
  apply u.price r (S.positive_r _ mj) low
  have l : 10*‖W-S.Q j x‖ ≤ 21*D := by
    linarith only [norm_sub_le_norm_sub_add_norm_sub W (S.Q i x) (S.Q j x),
      norm_sub_rev (S.Q i x) (S.Q j x),p.reach v.obs,small,diam]
  rw [residual_dot S j x j W]
  linarith only [v.obs.avoid mj h,pow_le_pow_left₀ (by positivity) l 2,sq_nonneg D]

theorem signed (g : Caps S b) (mj : j ∈ S.M) (h : x ∈ j)
    (small : 10*‖S.Q j x-S.Q i x‖ ≤ S.d k)
    (u : Costs (S.d k) (S.r i) (S.r j) ‖(S.L x).residual W‖ ‖normal S i x-normal S j x‖) :
    99*‖normal S i x-normal S j x‖ ≤
      100*inner ℝ (normal S i x-normal S j x) (Angular.axes b (sense b ((S.L x).residual W))).e :=
  p.signed_at v g mj h le_rfl small u

theorem compare (g : Caps S b) (m : Group S c J a t) (mj : j ∈ S.M) (h : x ∈ j)
    (small : 10*‖S.Q j x-S.Q i x‖ ≤ S.d k)
    (big : Large (S.r i) (S.r j) (t k) ‖normal S i x-normal S j x‖)
    (e : E ≤ S.d k ∨ (i = k ∧ E ≤ t k)) :
    Turn S i j x (Angular.axes b (sense b ((S.L x).residual W))) E := by
  have cost := p.costs v m.toMeasurements mj h small big
  have r := S.positive_r _ p.mem
  have d := S.positive_d _ p.root
  refine ⟨?_,?_⟩
  · unfold value
    rw [← inner_sub_left]
    exact p.signed v g mj h small cost
  rcases e with l|⟨rfl,l⟩
  · have w := (Height.h_bound (S.L x).unit (W-S.Q i x)).trans (p.reach v.obs)
    rw [projected] at w
    exact l.trans (cost.magnitude d r (norm_nonneg _) w)
  exact l.trans (cost.strong (pressure_identity m.toMeasurements p.root)
    (mul_pos (m.pa _ p.root) d) r (norm_nonneg _) (v.obs.narrow m p.root p.here))

end Link

end
end Voronoi.Stations
