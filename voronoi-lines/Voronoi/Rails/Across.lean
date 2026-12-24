import Voronoi.Rails.Fixed

/-!
# From a strict increase in depth to an advance on a common line
-/

namespace Voronoi.Rails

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
variable {f : Frame R3} {s₁ : Bool}
open Midpoints
variable {o : Bool}
variable {A₀ A₁ B₀ B₁ C₀ C₁ : ℝ} {Y₀ Y₁ : R3}
open Powers

/-- The factor 64 comes from rounding the spatial scale to the grid. -/
structure Close (A : ℝ) (O Z : R3) (ρ σ : ℝ) : Prop where
  left : ρ ≤ A*σ
  right : σ ≤ A*ρ
  place : dist O Z ≤ 64*(A^13*ρ)

namespace Address
variable (p : Address S a t i x y A O ρ R) (q : Address S a t j x v B Z σ H)
include p q

theorem travel (h : Close A O Z ρ σ) :
    10*‖S.Q j x-S.Q i x‖ ≤ A^14*ρ := by
  have a : ρ ≤ A^13*ρ := le_mul_of_one_le_left p.atCell.pos.le (one_le_pow₀ p.one)
  have b : σ ≤ A^13*ρ := h.right.trans (mul_le_mul_of_nonneg_right
    (le_self_pow₀ p.one (by decide)) p.atCell.pos.le)
  have c := mul_le_mul_of_nonneg_right (show 2000 ≤ A from le_trans (by norm_num) p.big)
    (mul_nonneg (pow_nonneg p.pos.le 13) p.atCell.pos.le)
  rw [← dist_eq_norm,pow_succ',mul_assoc]
  refine le_trans ?_ c
  rw [dist_comm]
  have u : dist (S.Q i x) O ≤ 50*ρ := (dist_comm _ _).le.trans p.near
  have v := q.near
  have w := h.place
  linarith only [a,b,u,v,w,dist_triangle (S.Q i x) O (S.Q j x),
    dist_triangle O Z (S.Q j x), dist_nonneg (x:=O) (y:=Z)]

theorem across (h : Close A O Z ρ σ) (s : Same S a i j x) (g : B ≤ A) :
    Rungs.Pair S a i j x y v (A^14*ρ) (A^(14+4)) :=
  ⟨p.own le_rfl (n:=14) (by decide),q.view g (n:=14) (by decide) h.right h.left,
    p.travel q h,s,p.aligned,p.error (by decide)⟩

/-- At the earlier mark the observed radius is far below the
reference radius. At the later one the two are closer on this scale. -/
theorem rise (big : 10^8 ≤ K) (near : R ≤ K*H) (far : K^3*S.r i ≤ R)
    (sep : B^4 ≤ K) : 10^8*S.r i ≤ S.r j := by
  have k := lt_of_lt_of_le (by norm_num : (0:ℝ) < 10^8) big
  have u : H ≤ K*S.r j :=
    le_trans q.above (mul_le_mul_of_nonneg_right sep q.pr.le)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos k)
  calc
    _ ≤ K^2*(K*S.r i) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right big p.pr.le) (sq_nonneg K)
    _ = K^3*S.r i := by ring
    _ ≤ K*(K*S.r j) := far.trans (near.trans (mul_le_mul_of_nonneg_left u k.le))
    _ = _ := by ring

theorem start (h : Close A O Z ρ σ) (s : Same S a i j x)
    (big : 10^8 ≤ K) (near : R ≤ K*H) (far : K^3*S.r i ≤ R)
    (sep : B^4 ≤ K) (l : K ≤ A) : Rungs.From S a i j x y v :=
  ⟨p.rise q big near far sep,_,_,p.across q h s
    ((le_self_pow₀ q.one (by decide : (4:ℕ) ≠ 0)).trans (sep.trans l))⟩

end Address

end
end Voronoi.Rails
