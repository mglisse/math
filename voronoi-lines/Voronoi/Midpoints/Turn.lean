import Voronoi.Midpoints.Bound
import Voronoi.Stations.Comparison

/-!
# Using the sign of a transverse obstacle for an arbitrary contact shift
-/

namespace Voronoi.Midpoints

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs
variable {b : Finset S.label → ℕ}

open Stations
variable {f : Frame R3} {s₀' : Bool}

/-- The sign is chosen locally at one winning line, before the other
mark and the comparison scale are known. -/
def Sign (S : Sample R3 χ) (a : Finset S.label → ℝ) (f : Frame R3) (i : Finset S.label)
    (x : S.label) (s : Bool) : Prop :=
  ∃ W, Probe S i x x (a i*S.d i) W ∧ sense f ((S.L x).residual W) = s

theorem choose_sign (g : Group S c J a t) (small : 1000*c ≤ 1) (f : Frame R3)
    (mi : i ∈ S.M) (mx : x ∈ i) : ∃ s, Sign S a f i x s := by
  obtain ⟨W,o⟩ := probe g small mi x mi mx
  exact ⟨_,W,o,rfl⟩

theorem positive_turn (g : Caps S f) (mi : i ∈ S.M) (mx : x ∈ i)
    (mj : j ∈ S.M) (nx : x ∈ j) (si : Sign S a f i x s₀')
    (diam : S.d i ≤ D) (move : 10*‖S.Q j x-S.Q i x‖ ≤ D) (wi : H ≤ a i*S.d i)
    (ri : 100000000*D^2 ≤ S.r i*angle S i j x*H)
    (rj : 100000000*D^2 ≤ S.r j*angle S i j x*H) :
    0 < inner ℝ (normal S i x-normal S j x) (Angular.axes f s₀').e := by
  obtain ⟨W,o,rfl⟩ := si
  have pi := S.positive_r _ mi
  have pj := S.positive_r _ mj
  have pp := (S.positive_d _ mi).trans_le diam
  have u : 0 ≤ angle S i j x := norm_nonneg _
  have w := wi.trans o.wide
  have v : Costs D (S.r i) (S.r j) ‖(S.L x).residual W‖ (angle S i j x) := by
    constructor
    · linarith only [mul_le_mul_of_nonneg_left w (mul_nonneg pi.le u),ri,sq_nonneg D]
    linarith only [mul_le_mul_of_nonneg_left w (mul_nonneg pj.le u),rj,sq_nonneg D]
  have h := (self_link mi mx).signed_at o g mj nx diam move v
  have l := pos_of_mul_pos_right ((sq_pos_of_pos pp).trans_le v.first)
    (by positivity)
  have p := pos_of_mul_pos_right l (norm_nonneg _)
  change 0 < ‖normal S i x-normal S j x‖ at p
  linarith only [h,p]

/-- For equal signs, a large turn would have to be positive in both
directions. The shift may exceed either diameter. -/
theorem turn (g : Caps S f) (mi : i ∈ S.M) (mx : x ∈ i)
    (mj : j ∈ S.M) (nx : x ∈ j) (si : Sign S a f i x s₀') (sj : Sign S a f j x s₀')
    (di : S.d i ≤ D) (dj : S.d j ≤ D) (move : 10*‖S.Q j x-S.Q i x‖ ≤ D)
    (wi : H ≤ a i*S.d i) (wj : H ≤ a j*S.d j) (ph : 0 ≤ H) (r : S.r j ≤ S.r i) :
    S.r j*angle S i j x*H ≤ 100000000*D^2 := by
  by_contra! deny
  have high := deny.le.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right r (show 0 ≤ angle S i j x from norm_nonneg _)) ph)
  have p := positive_turn g mi mx mj nx si di move wi high deny.le
  rw [norm_sub_rev] at move
  have e : angle S i j x = angle S j i x := norm_sub_rev _ _
  rw [e] at high deny
  have q := positive_turn g mj nx mi mx sj dj move wj deny.le high
  rw [inner_sub_left] at p q
  exact (sub_pos.mp q).asymm (sub_pos.mp p)

end
end Voronoi.Midpoints
