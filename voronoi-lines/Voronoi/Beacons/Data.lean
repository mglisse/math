import Voronoi.Beacons.Scene

/-!
# Data at one end of the short pair
-/

namespace Voronoi.Beacons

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
open Stations Midpoints
variable {f : Frame R3} {o : Bool} {P₀ : R3} {a₁ b₁ δ₁ : ℝ}
variable {o' : Bool}
open Rails Barriers

structure Entry (S : Sample R3 χ) (a t : Finset S.label → ℝ)
    (i : Finset S.label) (x y z : S.label) (A : ℝ)
    (f : Frame R3) (o o' : Bool) : Prop
    extends Both S a t i x y z A where
  caps : Caps S f
  sign : Sign S a f i x o
  way : Rungs.Predict S i x y o'
  labels : i = {x,y,z}
  gap : 10^10*length S i x y ≤ length S i x z

namespace Entry
variable (p : Entry S a t i x y z A f o o')
include p

theorem error : 10^20 * (A^10)^6 * Powers.width S i x y ≤ length S i x y := by
  have b : 10^20 ≤ A := le_trans (by norm_num) p.big
  apply le_of_mul_le_mul_left _ p.pos
  refine le_trans ?_ (p.thin.trans p.real)
  rw [← mul_assoc,← pow_mul]
  apply mul_le_mul_of_nonneg_right _ ((norm_nonneg _).trans (le_max_left ..))
  calc
    _ ≤ A*(A*A^(10*6)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right b (pow_nonneg p.pos.le _)) p.pos.le
    _ ≤ _ := by rw [← pow_succ',← pow_succ']; exact pow_le_pow_right₀ p.one (by decide)

theorem mark (d : InRange S i x y A O ρ) (l : 0 < ρ) :
    Barriers.Mark S a t i x y z (A^5*ρ) (A^10) f o o' := by
  refine ⟨⟨⟨d.view p.toThin le_rfl l,p.caps,p.sign,p.way,?_⟩,p.error⟩,
    p.long,p.labels,p.gap⟩
  have w : 0 ≤ Powers.width S i x y := (norm_nonneg _).trans (le_max_left ..)
  have g : (A^10)^4 ≤ (A^10)^6 := pow_le_pow_right₀ (one_le_pow₀ p.one) (by decide)
  linarith only [mul_le_mul_of_nonneg_right g w,p.error,
    mul_nonneg (pow_nonneg (pow_nonneg p.pos.le 10) 4) w]

theorem single :
    Barriers.Mark S a t i x y z (A^5*length S i x y) (A^10) f o o' :=
  p.mark (at_self p.hit p.one) p.pl

theorem neighbor (q : Entry S a t j x v u B f o o') (d : Near S t i j x y v) (g : B ≤ A) :
    View S a j x v (A^5*length S i x y) (A^10) :=
  (at_neighbor d p.toThin q.toThin le_rfl g).view q.toThin g p.pl

theorem close (d : Near S t i j x y v) :
    10*‖S.Q j x-S.Q i x‖ ≤ A^5*length S i x y := by
  have w := (d.move p.toThin le_rfl).top (show (10:ℝ) ≤ A from le_trans (by norm_num) p.big)
    p.pos.le (norm_nonneg _)
  exact w.step p.one (by decide) p.pl.le

end Entry

end
end Voronoi.Beacons
