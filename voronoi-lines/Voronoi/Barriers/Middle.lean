import Voronoi.Barriers.Probe
import Voronoi.Barriers.Transfer

/-!
# Pressure at a third mark with one of two short pairs
-/

namespace Voronoi.Barriers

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

structure Stop (S : Sample R3 χ) (a t : Finset S.label → ℝ)
    (i j k : Finset S.label) (x y v u z : S.label) (D B : ℝ)
    (f : Frame R3) (o o' : Bool) : Prop where
  first : End S a i x y D B f o o'
  last : End S a j x v D B f o o'
  other : End S a k x u D B f o o'
  near : 10*‖S.Q j x-S.Q i x‖ ≤ D
  low : 10*‖S.Q k x-S.Q i x‖ ≤ D
  high : 10*‖S.Q k x-S.Q j x‖ ≤ D
  returns : u = y ∨ u = v
  chord : 10^10*length S j x v ≤ length S j x z
  eq : S.d k = t k*a k
  rise : Rise S a t i j x z f o

namespace Stop
variable (p : Stop S a t i j k x y v u z D B f o o')
include p

theorem speed :
    S.r j*length S k x u ≤ 4*S.r k*length S j x v := by
  have pi := S.positive_r _ p.first.hit.mem
  have pk := S.positive_r _ p.other.hit.mem
  rcases p.returns with rfl|rfl
  · have l := p.first.speed p.other p.low
    have d := p.first.rate p.last p.near (by linarith only [p.rise.rise,pi])
    apply le_of_mul_le_mul_left _ pi
    linarith only [mul_le_mul_of_nonneg_left l (S.positive_r _ p.last.hit.mem).le,
      mul_le_mul_of_nonneg_left d pk.le]
  linarith only [p.last.speed p.other p.high,mul_pos pk (length_pos p.last.hit)]

theorem short (g : S.r k ≤ 2*S.r j) :
    16*length S k x u ≤ length S j x z := by
  have r := S.positive_r _ p.last.hit.mem
  apply le_of_mul_le_mul_left _ r
  linarith only [p.speed,mul_le_mul_of_nonneg_right g (length_pos p.last.hit).le,
    mul_le_mul_of_nonneg_left p.chord r.le,mul_pos r (length_pos p.last.hit)]

theorem length_rate :
    1000*S.r i*length S k x u ≤ S.r k*length S i x z := by
  have r := S.positive_r _ p.last.hit.mem
  have a := S.positive_r _ p.first.hit.mem
  have b := S.positive_r _ p.other.hit.mem
  apply le_of_mul_le_mul_left _ r
  linarith only [mul_le_mul_of_nonneg_left p.speed a.le,
    mul_le_mul_of_nonneg_left p.chord (mul_pos a b).le,
    mul_le_mul_of_nonneg_left p.rise.rate b.le,
    mul_pos (mul_pos a b) (length_pos p.last.hit)]

theorem reaches (g : S.r k ≤ 2*S.r j) :
    length S k x u ≤ 8*length S j x v := by
  apply le_of_mul_le_mul_left _ (S.positive_r _ p.last.hit.mem)
  linarith only [p.speed,mul_le_mul_of_nonneg_right g (length_pos p.last.hit).le]

theorem exclude (l : 1000*S.r i ≤ S.r k) (g : S.r k ≤ 2*S.r j)
    (small : 10^16*E*length S j x v ≤ t i)
    (size : t k ≤ E*length S k x u) (he : 0 ≤ E) : False := by
  have slow : 10^15*t k ≤ t i := by
    linarith only [size,small,mul_le_mul_of_nonneg_left (p.reaches g) he,
      mul_nonneg he (length_pos p.last.hit).le]
  have m := p.other.hit.mem
  have q : 0 < a k := pos_of_mul_pos_left (pos_of_mul_pos_right
    (p.other.pos.trans_le p.other.wide) (zero_le_one.trans p.other.one)) (S.positive_d _ m).le
  have z : 10^11*(10*S.d k)^2 ≤ t i*(a k*S.d k) := by
    have d := S.positive_d _ m
    have w := mul_le_mul_of_nonneg_right slow (mul_pos q d).le
    rw [← mul_assoc,← mul_assoc, mul_assoc (10^15:ℝ),← p.eq] at w
    linarith only [w,sq_nonneg (S.d k)]
  refine p.rise.exclude m p.other.hit.left p.other.sign l
    (p.first.shift p.other p.low (by linarith only [p.rise.pr,l]))
    (p.short g) p.length_rate (by linarith only [S.positive_d _ m]) ?_ z
  exact mul_le_mul_of_nonneg_left (Aspect.span m p.other.hit.left p.other.hit.right) (by norm_num)

end Stop

end
end Voronoi.Barriers
