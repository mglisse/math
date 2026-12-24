import Voronoi.Rails.View
import Voronoi.Midpoints.Track

/-!
# One radius for the observations of a fixed short-pair record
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

namespace Seen
variable (p : Seen S a t i x y A O ρ) (q : Seen S a t j x y B O ρ)

include p

theorem charge (g : B ≤ A) (q : Seen S a t j x y B O ρ) :
    2*(10^11*(A^7)^3*width S i x y) ≤ length S j x y := by
  have b : ScaleLe A 5 (S.d i) (length S j x y) :=
    p.down.trans p.pos.le (q.reach.grow q.pos.le g q.pl.le)
  have w : 0 ≤ width S i x y := le_max_of_le_left (norm_nonneg _)
  apply le_of_mul_le_mul_left _ (pow_pos p.pos 5)
  refine le_trans ?_ (p.thin.trans b)
  rw [← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ w
  calc
    _ = (2*10^11)*A^26 := by ring
    _ ≤ A*A^26 := mul_le_mul_of_nonneg_right (le_trans (by norm_num) p.big) (pow_nonneg p.pos.le _)
    _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ p.one (by decide)

include q

theorem follows (s : Same S a i j x) (r : S.r i ≤ S.r j) :
    2*(‖motion S j i x y‖ + ‖deviation S j i x y‖) ≤ length S i x y := by
  obtain ⟨f,s,g,u,v⟩ := s
  rcases le_total A B with h|h
  · have l := (q.own le_rfl (n:=3) le_rfl).track (p.own h (n:=3) le_rfl)
      g v u (q.move p le_rfl) r (.inl (le_refl _))
    exact (mul_le_mul_of_nonneg_left l
      (by norm_num : (0:ℝ) ≤ 2)).trans (q.charge h p)
  have l := (q.own h (n:=3) le_rfl).track (p.own le_rfl (n:=3) le_rfl)
    g v u (q.move p h) r (.inr (le_refl _))
  exact (mul_le_mul_of_nonneg_left l
      (by norm_num : (0:ℝ) ≤ 2)).trans (p.charge le_rfl p)

theorem compare (s : Same S a i j x) (r : S.r i ≤ S.r j) :
    length S i x y ≤ 2*((S.r i/S.r j)*length S j x y) := by
  have t : 2*‖deviation S j i x y‖ ≤ length S i x y := by
    linarith only [p.follows q s r,norm_nonneg (motion S j i x y)]
  have l := norm_sub_norm_le (S.Q i y-S.Q i x) ((S.r i/S.r j) • (S.Q j y-S.Q j x))
  rw [deviation,ratio_vector q.hit] at t
  rw [norm_sub_rev (S.Q i y-S.Q i x),norm_smul,Real.norm_of_nonneg (div_nonneg p.pr.le q.pr.le)] at l
  unfold length at *
  linarith only [l,t]

/-- It is the power at i, regardless of which observation has the
smaller width or the larger radius. -/
theorem radius (s : Same S a i j x) : ScaleLe A 4 (S.r j) (S.r i) := by
  rcases le_total (S.r i) (S.r j) with r|r
  case inr => exact le_trans r (le_mul_of_one_le_left p.pr.le (one_le_pow₀ p.one))
  have g : 2*length S j x y ≤ A^4*length S i x y := by
    refine le_trans (b:=200*ρ) (by linarith only [q.span]) ?_
    exact p.reach.top (le_trans (by norm_num) p.big) p.pos.le p.atCell.pos.le
  have d := p.compare q s r
  rw [← mul_assoc,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ q.pr] at d
  apply le_of_mul_le_mul_left _ p.pl
  linarith only [d,mul_le_mul_of_nonneg_left g p.pr.le]

end Seen

end
end Voronoi.Rails
