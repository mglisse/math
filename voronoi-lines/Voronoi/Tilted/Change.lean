import Voronoi.Tilted.Probe

/-!
# Trading the direction gap for a ratio of diameters
-/

namespace Voronoi.Tilted

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs Powers
variable {b : Finset S.label → ℕ}

namespace Located
variable (p : Data S a t) (l : Located S t O ρ i) (q : Located S t O ρ j)
include l q
include p

theorem diameter (h : Low S ρ i) (e : S.Hit i x y) (f : S.Hit j x y)
    (b : S.Hit i x u) (w : ShortAt S i x u) (v : End S j x) (d : S.d j ≤ 2*length S j x y) :
    Chords.slope S x u*S.d j ≤ 10000*S.d i := by
  have shift : ‖S.Q j x-S.Q i x‖ ≤ S.d i := by
    rw [norm_sub_rev]
    linarith only [l.shift q h ⟨_,b,w⟩ v,S.positive_d _ l.mem]
  have proj := (mul_le_mul_of_nonneg_left shift (p.pa _ l.mem).le).trans
    (mul_le_of_le_one_left (S.positive_d _ l.mem).le (p.one l.mem))
  have ratio : Chords.slope S x u*(S.r j/S.r i) ≤ 2000 := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (S.positive_r _ l.mem)).mpr (l.radius p q h b w v)
  have small := mul_le_mul ratio (Aspect.span e.mem e.left e.right)
    (length_pos e).le (by norm_num)
  have turn := mul_le_mul_of_nonneg_left (l.turn p q h b w v) (p.pa _ l.mem).le
  have pd := S.positive_d _ l.mem
  have pa := mul_le_of_le_one_left pd.le (p.one l.mem)
  have ps := p.gap_pos b w
  unfold ShortPairs.angle at turn
  unfold length at d
  linarith only [mul_le_mul_of_nonneg_left d ps.le,turn,small,
    mul_le_mul_of_nonneg_left (Returns.station p.toMeasurements e f) ps.le,
    mul_le_mul_of_nonneg_left proj ps.le,mul_le_mul_of_nonneg_left pa ps.le,
    mul_le_mul_of_nonneg_right (p.aligned b) pd.le,pd,pa]

theorem fine (h : Low S ρ i) (e : S.Hit i x y) (f : S.Hit j x y)
    (g : S.d i ≤ 2*length S i x y) (d : S.d j ≤ 2*length S j x y)
    (b : S.Hit i x u) (w : ShortAt S i x u) (v : End S j x) :
    Chords.slope S x u*a i ≤ 10^7*a j := by
  have z := l.diameter p q h e f b w v d
  have u₀ := p.gap_pos b w
  have k := p.pa _ q.mem
  have a₀ := mul_nonneg u₀.le k.le
  unfold Low at h
  apply le_of_mul_le_mul_right _ (S.positive_d _ l.mem)
  linarith only [mul_le_mul_of_nonneg_left (l.width_change p q e f g) u₀.le,
    mul_le_mul_of_nonneg_left z k.le,mul_le_mul_of_nonneg_left h.le a₀,
    mul_le_mul_of_nonneg_right (p.aligned b) (mul_pos k (S.positive_d _ l.mem)).le,
    mul_pos k (S.positive_d _ l.mem),mul_nonneg a₀ l.pos.le]

variable (r : Range S a m b)
include r

theorem coarse (e : S.Hit i x y) (f : S.Hit j x y) (g : S.d i ≤ 2*length S i x y)
    (d : ¬ Low S ρ j) :
    ceiling (b j)*a i^2 ≤ 10^50 := by
  have pm := r.upper q.mem
  have k : ceiling (b j)*(a j*S.d j) ≤ 10^5*ρ := by
    unfold Low at d
    linarith only [d,mul_le_mul_of_nonneg_right pm (S.positive_d _ q.mem).le,l.pos]
  have v := mul_le_mul_of_nonneg_left (l.width_change p q e f g) (Powers.pos (b j)).le
  apply le_of_mul_le_mul_right _ (p.pt _ l.mem)
  rw [show ceiling (b j)*a i^2*t i = ceiling (b j)*(a i*S.d i) by rw [p.size _ l.mem]; ring]
  linarith only [k,v,l.large,mul_le_mul_of_nonneg_right pm l.pos.le,
    mul_le_mul_of_nonneg_right pm (S.positive_d _ l.mem).le,
    diameter_le p.toMeasurements l.mem,p.pt _ l.mem]

end Located

end
end Voronoi.Tilted
