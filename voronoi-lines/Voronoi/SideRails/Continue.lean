import Voronoi.SideRails.Station

/-!
# The continuation past a terminal contact stays in a shallow layer
-/

namespace Voronoi.SideRails

open Finset Exponent Exponent.Mixed CenterSlice TiltedLevel
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {A : α → Site E} {B : β → Site E}
variable {i k : α} {j l : β} {f : Frame E}
variable {X Y P Q U N O : E} {t u s h a b c H L : ℝ} {D : Site E}
variable {F : Site E}

theorem beyond (x : s < a) (y : a < t)
    (u : lift f O L (rail D f O s) < L^2) (v : lift f O L (rail D f O a) = L^2) :
    L^2 < lift f O L (rail D f O t) := by
  let k := (a-s)/(t-s)
  have kp : 0 < k := div_pos (sub_pos.mpr x) (sub_pos.mpr (x.trans y))
  have kn : k < 1 := (div_lt_one (sub_pos.mpr (x.trans y))).mpr (sub_lt_sub_right y s)
  rw [read_affine (x.trans y).ne' a] at v
  have h := mix_bound (f:=f) (O:=O) (L:=L) kp.le kn.le (rail D f O t) (rail D f O s)
  change lift _ _ _ (mix _ _ k) = _ at v
  by_contra! p
  linarith only [h,v,mul_lt_mul_of_pos_left u (sub_pos.mpr kn),mul_le_mul_of_nonneg_left p kp.le]

theorem shallow (pos : 0 < L) (h : s ≤ L/100) (y : L/4 ≤ a) (z : t ≤ 2*L)
    (w : a ≤ t) (u : |up f O (rail D f O s)| ≤ L/100) (v : |up f O (rail D f O a)| ≤ L/100) :
    |up f O (rail D f O t)| ≤ L/4 := by
  have l : s < a := by linarith only [h,y,pos]
  let k := (t-s)/(a-s)
  have kp : 1 ≤ k := (one_le_div (sub_pos.mpr l)).mpr (sub_le_sub_right w s)
  have kn : k ≤ 10 := (div_le_iff₀ (sub_pos.mpr l)).mpr (by linarith only [h,y,z,pos])
  rw [read_affine l.ne' t,up_mix]
  change |k*_+(1-k)*_| ≤ _
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (zero_lt_one.trans_le kp),abs_of_nonpos (sub_nonpos.mpr kp)]
  linarith only [pos,mul_le_mul_of_nonneg_left v (zero_le_one.trans kp),
    mul_le_mul_of_nonneg_left u (neg_nonneg.mpr (sub_nonpos.mpr kp)),
    mul_le_mul_of_nonneg_right kn pos.le]

end
end Voronoi.SideRails
