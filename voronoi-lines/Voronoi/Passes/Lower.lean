import Voronoi.Views.Annulus
import Voronoi.Zoom.Ball

/-!
# Angular change at a smaller fraction of the pressure
-/

namespace Voronoi.Passes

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

/-- The angular lower bound uses a fraction of the pressure. In
particular, the transverse width can be larger than length / Q. -/
structure Ready (S : Sample R3 χ) (a t : Finset S.label → ℝ)
    (i : Finset S.label) (x y : S.label) (T : ℝ) : Prop where
  hit : S.Hit i x y
  thin : 100*a i ≤ 1
  same : ∀ z ∈ i, ‖(S.L z).u-(S.L x).u‖ ≤ 1/2
  small : 10^8*length S i x y ≤ S.d i
  width : 10*size S i x y ≤ length S i x y
  room : 10^8*size S i x y*T ≤ S.d i*length S i x y
  limit : T ≤ t i
  leave : 10^8*Chords.slope S x y*T ≤ length S i x y

theorem see (p : Ready S a t i x y A) (q : Ready S a t j x y B)
    (gap : Chords.slope S x y ≤ 1/2)
    (low : 100000*S.r i*angle S i j x ≤ A) : Interior.Clear S i j x y := by
  have n := slant p.hit p.width
  have h := mul_le_mul_of_nonneg_left low n.le
  refine ⟨⟨p.hit,q.hit,p.width,q.width,gap,?_⟩,p.small,?_⟩
  · apply le_of_mul_le_mul_left _ (S.positive_r _ p.hit.mem)
    rw [rate_mul p.hit]
    linarith only [h,p.leave,length_pos p.hit]
  linarith only [p.room,mul_le_mul_of_nonneg_left low
    (show 0 ≤ size S i x y from norm_nonneg _),
    mul_pos (S.positive_d _ p.hit.mem) (length_pos p.hit)]

theorem raised (g : Measurements S a t) (p : Ready S a t i x y A)
    (q : Ready S a t j x y B) (gap : Chords.slope S x y ≤ 1/2)
    (more : 1000*S.r i ≤ S.r j) :
    A < 100000*S.r i*angle S i j x := by
  by_contra! h
  exact ((see p q gap h).order g p.thin p.same (h.trans p.limit)).not_ge more

end
end Voronoi.Passes
