import Voronoi.Rails.Track

/-!
# Spatial and logarithmic ranges at a fixed long-pair record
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

structure Address (S : Sample R3 χ) (a t : Finset S.label → ℝ)
    (i : Finset S.label) (x y : S.label) (A : ℝ) (O : R3) (ρ R : ℝ) : Prop
    extends Seen S a t i x y A O ρ where
  below : S.r i ≤ R
  above : ScaleLe A 4 R (S.r i)

namespace Address
variable (p : Address S a t i x y A O ρ R) (q : Address S a t j x v A Z σ H)
include p

theorem rev : Address S a t i y x A O ρ R := ⟨p.toSeen.rev,p.below,p.above⟩

theorem positive : 0 < R := p.pr.trans_le p.below

theorem at_long (h : Tilted.Located S t X τ i) : Seen S a t i x y A X τ :=
  ⟨p.toThin,h⟩

include q

theorem fixed (h : Tilted.Located S t X τ i) (g : Tilted.Located S t X τ j)
    (s : Same S a i j x) :
    ScaleLe A 12 ρ σ ∧ ScaleLe A 12 R H ∧ ScaleLe A 12 (dist O Z) σ := by
  let c := p.at_long h
  let d := q.at_long g
  have a₀ : ScaleLe A 4 ρ τ := p.up.trans p.pos.le c.down
  have b₀ : ScaleLe A 4 τ σ := d.up.trans p.pos.le q.down
  have v₀ : ScaleLe A 8 ρ σ := a₀.trans p.pos.le b₀
  refine ⟨v₀.step p.one (by decide) q.atCell.pos.le,?_,?_⟩
  · have l := p.above.trans p.pos.le (d.advance c le_rfl s.symm)
    exact le_trans l (mul_le_mul_of_nonneg_left q.below (pow_nonneg p.pos.le _))
  have b : ScaleLe A 8 τ σ := b₀.step p.one (by decide) q.atCell.pos.le
  have w : dist O Z ≤ 200*(A^8*σ) := by
    have d₁ : ρ ≤ A^8*σ := v₀
    have d₂ : τ ≤ A^8*σ := b
    have d₃ := le_mul_of_one_le_left q.atCell.pos.le (one_le_pow₀ (n:=8) p.one)
    linarith only [p.near,q.near,c.near,d.near,d₁,d₂,d₃,dist_triangle_right O X (S.Q i x),
      dist_triangle_right X Z (S.Q j x),dist_triangle O X Z]
  have v : ScaleLe A 9 (dist O Z) σ := by
    rw [ScaleLe,pow_succ',mul_assoc]
    exact w.trans (mul_le_mul_of_nonneg_right (le_trans (by norm_num) p.big)
      (mul_nonneg (pow_nonneg p.pos.le _) q.atCell.pos.le))
  exact v.step p.one (by decide) q.atCell.pos.le

end Address

end
end Voronoi.Rails
