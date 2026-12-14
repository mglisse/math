import Voronoi.AngularScale.Moment

/-!
# Stations and the direction order at any of the selected points
-/

namespace Voronoi.AngularScale

open Finset Exponent Exponent.Count Exponent.Nearest Angular AngularCount
open scoped Classical
noncomputable section

variable {E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m n q B : ℕ} {a b c d i j h l y z : α} {F G : α → α → Prop}
variable {V : Finset α} {left : α → Prop} {L : α → Site E} {f : Frame E}
variable {ε K θ r x t : ℝ} {H X w : α → α → ℝ} {T : Fin m → ℝ}
variable {o W : ℝ} {ω : Fin m → ℝ}

def slope (f : Frame E) (L : α → Site E) (θ x : ℝ) (i j : α) :=
  inner ℝ ((L j).u-(L i).u) (f.V θ x)

def avg (f : Frame E) (L : α → Site E) (θ r x : ℝ) (i j : α) :=
  ((L j).station (r • f.V θ x)+(L i).station (r • f.V θ x))/2

theorem perturb (g : Scale ε K)
    (mi : Small f (L i) ε θ) (mj : Small f (L j) ε θ)
    (pt : 0 < θ) (size : θ ≤ 1) (hx : |x| ≤ ε*θ)
    (st : f.Stable ((L j).u-(L i).u) θ) (p : 0 < D f L θ i j) :
    D f L θ i j/2 ≤ slope f L θ x i j ∧ slope f L θ x i j ≤ 2*D f L θ i j := by
  let v := (L j).u-(L i).u
  have b := spread mj mi (g.window pt size (show |(0:ℝ)| ≤ ε*θ by
    rw [abs_zero]; exact (mul_pos g.pos pt).le)) st
  change θ*‖v‖ ≤ 3*|D f L θ i j| at b
  rw [abs_of_pos p] at b
  have d := abs_real_inner_le_norm v f.e
  rw [f.norme,mul_one] at d
  have h : |x| ≤ (1/1000)*θ := hx.trans
    (mul_le_mul_of_nonneg_right (g.tiny.trans (by norm_num [η])) pt.le)
  have e : slope f L θ x i j = D f L θ i j + x*inner ℝ v f.e := by
    simp only [slope,D,Frame.dotV,zero_mul,add_zero,v]
  have z : |x*inner ℝ v f.e| ≤ (1/1000)*θ*‖v‖ := by
    rw [abs_mul]
    exact mul_le_mul h d (abs_nonneg _) (by positivity)
  rw [abs_le] at z
  constructor <;> linarith only [e,p,b,z.1,z.2]

namespace Moment
variable (s : Moment F f L ε K θ H X w o)
include s

theorem tilt (mi : live F i) (mj : live F j) (ord : statistic f L θ i < statistic f L θ j)
    (hx : |x| ≤ ε*θ) :
    D f L θ i j/2 ≤ slope f L θ x i j ∧ slope f L θ x i j ≤ 2*D f L θ i j :=
  perturb s.basic (s.near mi) (s.near mj) s.pos s.size hx (s.dir mj mi)
    (by rw [dif]; exact sub_pos.mpr ord)

theorem before (mi : live F i) (mj : live F j) (ord : statistic f L θ i < statistic f L θ j)
    (pr : 0 < r) (hx : |x| ≤ ε*θ) :
    (L i).station (r • f.V θ x) < (L j).station (r • f.V θ x) := by
  have d : 0 < D f L θ i j := by rw [dif]; exact sub_pos.mpr ord
  have p := (half_pos d).trans_le (s.tilt mi mj ord hx).1
  unfold slope at p
  rw [inner_sub_left,sub_pos] at p
  simp only [Site.station,real_inner_smul_right]
  exact mul_lt_mul_of_pos_left p pr

theorem bound (cb : F c b) : |avg f L θ (H c b) (X c b) c b| ≤ 3*ε*H c b*θ := by
  have v := s.center cb
  have i := (s.near (fst cb)).station s.pos.le v.width v.pos.le
  have j := (s.near (snd cb)).station s.pos.le v.width v.pos.le
  unfold avg
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num)]
  exact (abs_add_le ..).trans ((add_le_add j i).trans_eq (by ring))

end Moment

end
end Voronoi.AngularScale
