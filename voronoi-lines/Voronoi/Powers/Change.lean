import Voronoi.Powers.Spread

/-!
# One estimate for a shared node and for a return to a small ball
-/

namespace Voronoi.Powers

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}

open ShortPairs
namespace Bounds

variable (h : Bounds S m b₀') (p : Measurements S a t)
include h p

theorem change (f : S.Hit i x y) (g : S.Hit j x y)
    (pr : 0 ≤ r) (near : dist (S.Q i x) (S.Q j x) ≤ r)
    (next : dist (S.Q i y) (S.Q j y) ≤ r) (small : ceiling (b₀' j)*width S j x y ≤ 2*r) :
    ceiling (b₀' j)*S.d i ≤ 14*ceiling (b₀' i+m)*r := by
  have v : width S i x y ≤
      Bundle.gap (S.L x).u (S.L y).u * r + width S j x y :=
    Visits.change _ _ _ _ near next
  have k : ceiling (b₀' j)*width S i x y ≤ 14*r := by
    linarith only [mul_le_mul_of_nonneg_left v (pos (b₀' j)).le,
      mul_le_mul_of_nonneg_right (h.angle p g) pr,small]
  calc
    _ ≤ ceiling (b₀' j)*(ceiling (b₀' i+m)*width S i x y) :=
      mul_le_mul_of_nonneg_left (h.wide f) (pos _).le
    _ = ceiling (b₀' i+m)*(ceiling (b₀' j)*width S i x y) := by ring
    _ ≤ ceiling (b₀' i+m)*(14*r) := mul_le_mul_of_nonneg_left k (pos _).le
    _ = _ := by ring

/-- Only one foot has to return. A short chord would put the other one
near its old position as well, so the two indices would have to be close. -/
theorem grow (f : S.Hit i x y) (g : S.Hit j x y)
    (near : ‖S.Q j x-S.Q i x‖ ≤ S.d i)
    (far : top S m b₀' i ≤ S.d j) :
    10^20*S.d i < length S j x y := by
  by_contra! deny
  have d := S.positive_d _ f.mem
  let r := 10^21*S.d i
  have a₀ : dist (S.Q i x) (S.Q j x) ≤ r := by
    rw [dist_comm,dist_eq_norm]
    unfold r
    linarith only [near,d]
  have b : dist (S.Q i y) (S.Q j y) ≤ r := by
    rw [← dist_eq_norm] at near
    unfold r
    have z := Aspect.span f.mem f.left f.right
    rw [← dist_eq_norm] at z
    unfold length at deny
    rw [← dist_eq_norm] at deny
    linarith only [near,deny,z,d,dist_comm (S.Q i x) (S.Q j x),
      dist_comm (S.Q j x) (S.Q j y),dist_triangle (S.Q i y) (S.Q i x) (S.Q j y),
      dist_triangle (S.Q i x) (S.Q j x) (S.Q j y)]
  have l : ceiling (b₀' j) ≤ 10^25*ceiling (b₀' i+m) := by
    rcases h.again f g with z|z
    · apply le_of_mul_le_mul_right _ d
      have w := h.change p f g (r:=r) (by unfold r; positivity) a₀ b
        (by unfold r; linarith only [z,deny,d])
      unfold r at w
      linarith only [w,mul_pos (pos (b₀' i+m)) d]
    linarith only [mul_le_mul_of_nonneg_left (h.angle p g) (pos (b₀' i+m)).le,
      mul_le_mul_of_nonneg_left z (pos (b₀' j)).le,pos (b₀' i+m)]
  have k := inc.lt_iff_lt.mp (l.trans_lt (large _))
  have s := inc.monotone (Nat.add_le_add_right k.le m)
  have e := (h.wide g).trans (mul_le_mul s ((width_le _ _ _ _).trans deny)
    (le_trans (norm_nonneg _) (le_max_left _ _)) (pos _).le)
  unfold top at far
  linarith only [far,e,mul_lt_mul_of_pos_right (jump m (b₀' i)) d,
    mul_pos (pos (b₀' i+m+10+m)) d]

theorem together (f : S.Hit i x y) (g : S.Hit j x y)
    (pr : 0 ≤ r) (near : dist (S.Q i x) (S.Q j x) ≤ r)
    (next : dist (S.Q i y) (S.Q j y) ≤ r)
    (small : S.d j ≤ r) (fit : r ≤ 1000*top S m b₀' i) :
    b₀' j ≤ b₀' i+2*m+111 := by
  have d := S.positive_d _ f.mem
  have w : ceiling (b₀' j)*width S j x y ≤ 2*r := by
    rw [width,mul_max_of_nonneg _ _ (pos _).le]
    exact (max_le (limit_self h g.mem g.left g.right) (limit_self h g.mem g.right g.left)).trans
      (mul_le_mul_of_nonneg_left small zero_le_two)
  have l := h.change p f g pr near next w
  apply inc.le_iff_le.mp
  apply le_of_mul_le_mul_right _ d
  unfold top at fit
  have v := mul_le_mul_of_nonneg_left fit (pos (b₀' i+m)).le
  have a₀ := mul_lt_mul_of_pos_right (price m (b₀' i)) d
  have a₁ := mul_pos (mul_pos (pos (b₀' i+m)) (zero_lt_one.trans_le (thick m (b₀' i)))) d
  linarith only [l,a₀,a₁,v]

end Bounds

end
end Voronoi.Powers
