import Voronoi.Views.Other

/-!
# On a repeated short pair the earlier scale bounds the new angle from below
-/

namespace Voronoi.Views

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open ContactOrder hiding value angle
open Stations
variable {b : Frame R3} {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open ShortPairs Soft

/-- Suppose i is observed at a larger angular scale than j. The
readings at i are accurate in units of its own pressure and H. -/
theorem later (f : Interior.Clear S i j x y)
    (g : Measurements S a t) (thin : 100*a i ≤ 1) (thin' : 100*a j ≤ 1)
    (same : ∀ z ∈ i, ‖(S.L z).u-(S.L x).u‖ ≤ 1/2)
    (same' : ∀ z ∈ j, ‖(S.L z).u-(S.L x).u‖ ≤ 1/2)
    (small : 10^8*length S j x y ≤ S.d j)
    (room : 10^8*size S j x y*t j ≤ S.d j*length S j x y)
    (bands : 1000*S.r j ≤ S.r i ∨ 1000*S.r i ≤ S.r j)
    (turn : 100000*S.r i*angle S i j x ≤ t i) :
    1000*S.r j ≤ S.r i ∧ t j < 100000*S.r j*angle S i j x := by
  have more := bands.resolve_right (f.order g thin same turn).not_ge
  exact ⟨more,force f.toSeen g thin' same' small room more⟩

/-- This lower bound does not require the angular axis to be close to
both normals at the scale of the earlier observation. -/
theorem gap (mj : j ∈ S.M)
    (turn : t j < 100000*S.r j*angle S i j x)
    (small : 400000*S.r j*‖normal S j x-N‖ ≤ t j) :
    t j < 200000*S.r j*‖normal S i x-N‖ ∧
    angle S i j x ≤ 2*‖normal S i x-N‖ ∧
    2*‖normal S j x-N‖ ≤ ‖normal S i x-N‖ := by
  have r := S.positive_r _ mj
  have g : angle S i j x ≤ ‖normal S i x-N‖ + ‖normal S j x-N‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub (normal S i x) N (normal S j x)
    rw [norm_sub_rev N] at this
    exact this
  have p := mul_le_mul_of_nonneg_left g r.le
  have wider : 2*‖normal S j x-N‖ ≤ ‖normal S i x-N‖ := by
    apply le_of_mul_le_mul_left _ r
    linarith only [turn,small,p,mul_nonneg r.le (norm_nonneg (normal S j x-N))]
  refine ⟨?_,?_,wider⟩
  · linarith only [turn,small,p,mul_nonneg r.le (norm_nonneg (normal S j x-N))]
  linarith only [g,wider,norm_nonneg (normal S j x-N)]

theorem skip (p : 0 < r) (q : 200000*r*θ < T)
    (a : 200000*r*ε ≤ T) (b : T < 200000*r*δ) : θ < δ ∧ ε < δ := by
  exact ⟨lt_of_mul_lt_mul_left (q.trans b) (by positivity : 0 ≤ 200000*r),
    lt_of_mul_lt_mul_left (a.trans_lt b) (by positivity : 0 ≤ 200000*r)⟩

end
end Voronoi.Views
