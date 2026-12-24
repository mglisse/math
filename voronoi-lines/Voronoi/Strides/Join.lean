import Voronoi.Strides.Sign

/-!
# Joining turns across a large station displacement
-/

namespace Voronoi.Strides

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open ContactOrder hiding value
open Stations
variable {b : Frame R3} {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}

/-- The tolerances at both input steps are preserved. In particular
the second step is allowed to have much smaller radius than the first. -/
structure Joined (S : Sample R3 χ) (b : Frame R3) (t : Finset S.label → ℝ)
    (i j k : Finset S.label) (x : S.label) : Prop where
  turn : 9*‖normal S i x-normal S k x‖ ≤ 10*(value S b i x-value S b k x)
  first : t i ≤ 100*S.r i*(value S b i x-value S b k x)
  next : t j ≤ 100*S.r j*(value S b i x-value S b k x)

theorem discount (q : Range S i j x D R)
    (gap : 10^20*t i*D^2 ≤ t j*S.d i^2) :
    10^20*t i*S.r j ≤ t j*R := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (S.positive_d _ q.mem))
  linarith only [mul_le_mul_of_nonneg_right gap q.positive.le,
    congrArg (fun z => 10^20*t i*z) q.scaled]

theorem fails (p : 0 < T) (s₀ : 0 < s) (h : 0 < R)
    (q : ¬Large r R T δ) (k : 10^20*T*s ≤ E*R)
    (pos : 0 ≤ δ) : 10000*s*δ ≤ E ∧ 10000*T*s ≤ E*r := by
  have sm := (not_or.mp q).1
  have sr := lt_of_not_ge sm
  have er : 0 < E := pos_of_mul_pos_left
    (lt_of_lt_of_le (by positivity) k) h.le
  have u : R*δ ≤ 10^15*T := by
    rcases not_and_or.mp (not_or.mp q).2 with l|l
    · linarith only [l,mul_le_mul_of_nonneg_right sr.le pos]
    linarith only [l,p]
  refine ⟨le_of_mul_le_mul_left ?_ h,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left u s₀.le,k,mul_pos p s₀]
  linarith only [mul_le_mul_of_nonneg_left sr.le er.le,k,mul_pos p s₀]

/-- Insert an observation at an intermediate time on the edge of the
last observation. No bound on the ratio of the two radii is required. -/
theorem join (q : Range S i j x D R)
    (f : Predicts S b t i x e)
    (u : Turn S j k x (Angular.axes b e) (t j))
    (p : 0 < t i) (gap : 10^20*t i*D^2 ≤ t j*S.d i^2) :
    Joined S (Angular.axes b e) t i j k x := by
  let B₀ := Angular.axes b e
  have n := norm_sub_le_norm_sub_add_norm_sub (normal S i x) (normal S j x) (normal S k x)
  have r := S.positive_r _ q.mem
  have s := S.positive_r _ q.later
  have g := discount q gap
  have h := q.positive
  have a : 0 < t j := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) g) h.le
  by_cases z : Large (S.r i) R (t i) ‖normal S i x-normal S j x‖
  · have v := f q z
    have d := u.strict s a
    have l := v.strict r p
    refine ⟨?_,?_,?_⟩
    · linarith only [v.angle,u.angle,n,norm_nonneg (normal S i x-normal S k x)]
    · linarith only [v.amount,mul_le_mul_of_nonneg_left v.angle r.le,
        mul_le_mul_of_nonneg_left d.le r.le,p]
    linarith only [u.amount,mul_le_mul_of_nonneg_left u.angle s.le,
      mul_le_mul_of_nonneg_left l.le s.le,a]
  obtain ⟨small,low⟩ := fails p s h z g (norm_nonneg _)
  have w : 100*‖normal S i x-normal S j x‖ ≤ ‖normal S j x-normal S k x‖ := by
    apply le_of_mul_le_mul_left _ s
    linarith only [small,u.amount,a]
  have high := val_le (S:=S) B₀ j i x x
  rw [norm_sub_rev] at high
  have v : 9*‖normal S i x-normal S k x‖ ≤ 10*(value S B₀ i x-value S B₀ k x) := by
    unfold B₀ at *
    linarith only [n,w,u.angle,high,norm_nonneg (normal S j x-normal S k x)]
  have l : t j ≤ 100*S.r j*(value S B₀ i x-value S B₀ k x) := by
    unfold B₀ at *
    linarith only [u.amount,a,mul_le_mul_of_nonneg_left w s.le,
      mul_le_mul_of_nonneg_left high s.le,mul_le_mul_of_nonneg_left u.angle s.le]
  refine ⟨v,le_of_mul_le_mul_left ?_ s,l⟩
  unfold B₀ at l
  linarith only [low,mul_le_mul_of_nonneg_left l r.le,mul_pos p s]

end
end Voronoi.Strides
