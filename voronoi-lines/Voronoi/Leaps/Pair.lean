import Voronoi.Leaps.Band

/-!
# A fixed bit prevents two large later chords from sharing one region
-/

namespace Voronoi.Leaps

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
open ShortPairs Midpoints
variable {b : Frame R3} {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
variable {f : Frame R3} {s₁ : Bool} {w : Finset S.label → ℝ}

theorem forces (u : View S a j x y D B) (v : View S a k x y D B)
    (g : Stations.Caps S f) (sj : Sign S a f j x s₁) (sk : Sign S a f k x s₁)
    (move : 10*‖S.Q k x-S.Q j x‖ ≤ D) (n : Powers.width S j x y ≤ H)
    (gap : 201*length S j x y ≤ length S k x y)
    (earlier : ∀ z, z = x ∨ z = y → dist (S.Q j z) O ≤ 2*length S j x y)
    (late : TwoScales.Small S O (length S k x y) k (TwoScales.head e x y)) :
    length S k x y < 2*(10^11*B^3*H) := by
  apply lt_of_lt_of_le (Annular.escape u.hit gap earlier late)
  rcases le_total (S.r k) (S.r j) with l|l
  · have t₀ := u.track v g sj sk move l (.inl n)
    linarith only [t₀,norm_nonneg (deviation S j k x y)]
  rw [norm_sub_rev] at move
  have t₀ := v.track u g sk sj move l (.inr n)
  have h : ‖motion S j k x y‖ = ‖motion S k j x y‖ := norm_sub_rev _ _
  rw [h]
  linarith only [t₀,norm_nonneg (deviation S k j x y)]

def error (S : Sample R3 χ) (i : Finset S.label) (x y : S.label) (H R : ℝ) :=
  Bundle.gap (S.L x).u (S.L y).u * (4*(R^2*H)) + Powers.width S i x y

theorem jump (p : Row S a w O i x y) (q : Row S a w O j x y) (r : Row S a w O k x y)
    (g : Stations.Caps S f) (sj : Sign S a f j x s₁) (sk : Sign S a f k x s₁)
    (d : 0 < H) (big : 1 ≤ R) (u : S.d i ≤ R*H)
    (n : H ≤ length S j x y) (l : w j ≤ w k)
    (gap : 201*length S j x y ≤ length S k x y)
    (late : TwoScales.Small S O (length S k x y) k (TwoScales.head e x y))
    (thin : 2*(10^11*(100*R^2)^3 * error S i x y H R) ≤ H) :
    R*H < w k := by
  by_contra! deny
  have b₀ : H ≤ length S k x y := by linarith only [gap,d,n]
  have hi : S.d i ≤ R^2*H :=
    u.trans (mul_le_mul_of_nonneg_right (by nlinarith only [big]) d.le)
  have hj := q.growth n (l.trans deny) d
  have hk := r.growth b₀ deny d
  have m := r.near q hk hj (.inl rfl)
  rw [dist_eq_norm] at m
  have v₀ : 10*‖S.Q k x-S.Q j x‖ ≤ 100*R^2*H :=
    by linarith only [m,hj,S.positive_d _ q.hit.mem]
  have n₀ : Powers.width S j x y ≤ error S i x y H R :=
    Visits.change _ _ _ _ (q.near p hj hi (.inl rfl)) (q.near p hj hi (.inr rfl))
  exact (forces (q.view n (l.trans deny) d) (r.view b₀ deny d) g sj sk v₀ n₀ gap
    q.box late).not_ge (thin.trans b₀)

end
end Voronoi.Leaps
