import Voronoi.Stretch.Fall

/-!
# Four separated observations at a long pair
-/

namespace Voronoi.Stretch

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
open Powers

/-- The extra line has much smaller transverse width than that
predicted by the square of the length ratio. -/
structure Partner (S : Sample R3 χ) (a : Finset S.label → ℝ)
    (i : Finset S.label) (x y u : S.label) (κ : ℝ) : Prop where
  hit : S.Hit i x u
  ratio : κ*length S i x y = length S i x u
  tilt : Chords.slope S x u ≤ 1
  thin : 10^13*width S i x u ≤ κ^2*(a i*S.d i)

namespace Fall
variable (p : Fall S a t i j x y κ)
include p

theorem probe (g : Partner S a i x y u κ)
    (low : 10^10*Chords.slope S x y ≤ a j) (cap : angle S i j x ≤ 1) :
    Probe S i j x y u κ := by
  have v := p.move low cap
  refine ⟨v,g.hit,g.ratio,?_,g.tilt,?_,p.reach u g.hit.right⟩
  · have e : κ^2 ≤ κ := by rw [sq]; exact mul_le_of_le_one_left p.positive.le p.part
    have d := mul_le_mul e (show a i*S.d i ≤ length S i x y by
      linarith only [mul_le_mul_of_nonneg_right p.left.small p.left.pd.le,
        p.left.long,p.left.pd]) (mul_pos p.left.pa p.left.pd).le p.positive.le
    have h : ‖side S i u x‖ ≤ width S i x u := le_max_right ..
    linarith only [d,h,g.thin,g.ratio,length_pos g.hit]
  have h : ‖side S i x u‖ ≤ width S i x u := le_max_left ..
  linarith only [h,g.thin,mul_le_mul_of_nonneg_left p.front (sq_nonneg κ),
    mul_pos (sq_pos_of_pos p.positive) v.positive]

omit p in
theorem next_gap (q : Fall S a t j k x y τ) :
    10^10*Chords.slope S x y ≤ a j := by
  linarith only [q.right.tilt,q.strict,q.right.pa]

end Fall

/-- Only the first observation needs the extra line. -/
theorem four (p : Fall S a t i j x y κ) (q : Fall S a t j k x y τ)
    (h : Fall S a t k l x y θ) (g : Partner S a i x y u κ)
    (near : ‖S.Q i x-S.Q k x‖ ≤ 10^28*t i)
    (cap : angle S i j x ≤ 1) (cap' : angle S i k x ≤ 1) : False := by
  have v : Fall S a t i k x y κ :=
    ⟨p.left,q.right,near,p.part,by linarith only [p.drop,q.strict,q.right.pa]⟩
  have b := p.probe g (Fall.next_gap q) cap
  have d := v.probe g (Fall.next_gap h) cap'
  linarith only [d.unique_scale b,q.large,length_pos p.right.hit]

end
end Voronoi.Stretch
