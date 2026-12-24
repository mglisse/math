import Voronoi.ContactOrder.Basic

/-!
# A tangent sphere viewed from a line
-/

namespace Voronoi.Watch

open Exponent Exponent.Count Nearest ContactOrder
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X Y Z N T U P : R3}
variable {r s b B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ}

/-- Vector from the station to its projection on the other line. -/
def perp (v : Site R3) (X : R3) := v.foot X - X

/-- Component of an inward unit normal on the other line. -/
def read (N : R3) (v : Site R3) := inner ℝ N v.u

theorem perp_orth (v : Site R3) (X : R3) : inner ℝ v.u (perp v X) = 0 := by
  rw [show perp v X = -v.residual X by rw [perp,Site.residual,neg_sub],inner_neg_right,
    Site.residual_orth,neg_zero]

theorem foot_add (v : Site R3) (X N : R3) (s : ℝ) :
    v.foot (X+s • N) = v.foot X + (s * read N v) • v.u := by
  rw [Site.foot,Site.foot,Site.atStation,Site.atStation,Site.station,Site.station,
    inner_add_right,real_inner_smul_right,real_inner_comm N v.u,read,add_smul,add_assoc]

structure Sphere (u : Site R3) where
  q : R3
  n : R3
  r : ℝ
  onLine : u.foot q = q
  orth : inner ℝ u.u n = 0
  unit : ‖n‖ = 1
  pos : 0 < r

namespace Sphere
variable (A : Sphere u)

def center := A.q + A.r • A.n
def shift (Z : R3) := u.station A.q - u.station Z
def Safe (v : Site R3) := A.r ≤ ‖v.residual A.center‖
def Tied (v : Site R3) := A.r = ‖v.residual A.center‖
def len (v : Site R3) := ‖v.foot A.center - A.q‖

theorem base (h : u.foot Z = Z) : A.q = Z + A.shift Z • u.u := by
  have g : A.q-Z = A.shift Z • u.u := by
    calc
      _ = u.foot A.q - u.foot Z := by rw [A.onLine,h]
      _ = _ := by
        rw [Site.foot,Site.foot,Site.atStation,Site.atStation,add_sub_add_left_eq_sub,
          ← sub_smul,shift]
  exact (sub_eq_iff_eq_add'.mp g)

theorem shift_norm (h : u.foot Z = Z) : |A.shift Z| = ‖A.q-Z‖ := by
  have eq := sub_eq_iff_eq_add'.mpr (A.base h)
  rw [eq,norm_smul,u.unit,mul_one,Real.norm_eq_abs]

theorem own : u.foot A.center = A.q := by
  rw [center,foot_add,read,real_inner_comm,A.orth,mul_zero,zero_smul,add_zero,A.onLine]

theorem chord (v : Site R3) :
    v.foot A.center - A.q = perp v A.q + (A.r*read A.n v) • v.u := by
  rw [center,foot_add,perp]
  abel

theorem len_sq (v : Site R3) :
    A.len v ^ 2 = ‖perp v A.q‖ ^ 2 + (A.r*read A.n v) ^ 2 := by
  rw [len,A.chord,norm_add_sq_real,real_inner_smul_right,real_inner_comm,
    perp_orth,mul_zero,mul_zero,add_zero,norm_smul,v.unit,mul_one,Real.norm_eq_abs,sq_abs]

end Sphere

end
end Voronoi.Watch
