import Voronoi.Exponent.NearOrder

/-!
# Viewing angle growth away from the axis

The sign of one projection at the earlier mark determines the order of
the two viewing angles. The penalty A/|w| is bounded below at that
mark. Only at the later mark is an upper bound needed.
-/

namespace Voronoi.Exponent.Nearest

open Finset Polar
open scoped Classical

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {C H δ k K c : ℝ} {N : E}
variable {i j : Finset S.label} {x y : S.label} {dir : Bool}

def Away (S : Sample E χ) (N : E) (c : ℝ) :=
  ∀ i ∈ S.M, c*S.d i ≤ ‖S.W N i‖

structure Criterion (S : Sample E χ) (N : E) (k C : ℝ) (dir : Bool) : Prop where
  near : ∀ i ∈ S.M, ∀ j ∈ S.M, ‖S.T N j-S.T N i‖ ≤ k/(8*C)
  select : ∀ i ∈ S.M, ∃ x ∈ i, S.d i/2 ≤ ‖S.Q i x‖ ∧
    decide (inner ℝ (S.T N i) (S.Q i x) ≤ k*S.d i) = dir

theorem Away.sub {U : Finset (Finset S.label)} (a : Away S N c) (h : U ⊆ S.M) :
    Away (S.within U h) N c := fun _ hi => a _ (h hi)

theorem Criterion.sub {U : Finset (Finset S.label)} (a : Criterion S N k C dir)
    (h : U ⊆ S.M) : Criterion (S.within U h) N k C dir :=
  ⟨fun _ hi _ hj => a.near _ (h hi) _ (h hj), fun _ hi => a.select _ (h hi)⟩

namespace Away

theorem pos (a : Away S N c) (pc : 0 < c) (hi : i ∈ S.M) : 0 < ‖S.W N i‖ :=
  (mul_pos pc (S.positive_d i hi)).trans_le (a i hi)

theorem unit (a : Away S N c) (pc : 0 < c) (hi : i ∈ S.M) : ‖S.T N i‖ = 1 :=
  Frame.dir_unit (a.pos pc hi)

theorem view (a : Away S N c) (pc : 0 < c) (A : Axis S N C) (hi : i ∈ S.M) :
    0 < β S N i := div_pos (a.pos pc hi) (A.alt hi)

theorem penalty {u v X Y d : ℝ}
    (pk : 0 < k) (sk : k ≤ 1) (rate : 100*C*k = 1)
    (hd : 0 < d) (px : 0 < X) (py : 0 < Y)
    (hx : X ≤ C*d) (hy : 4*C^2*d ≤ k*Y)
    (large : d/2 ≤ u) (bound : u ≤ C*d) (pv : 0 ≤ v) (small : v ≤ k/16*d) :
    10*k*d ≤ ((u^2-v^2)/2)/X ∧ ((u^2-v^2)/2)/Y ≤ k*d/4 := by
  have sv : v ≤ d/16 := by linarith only [small,mul_le_mul_of_nonneg_right sk hd.le]
  have av : d^2/10 ≤ (u^2-v^2)/2 := by
    linarith only [pow_le_pow_left₀ (by positivity) large 2,pow_le_pow_left₀ pv sv 2,
      sq_nonneg d]
  have bv : (u^2-v^2)/2 ≤ C^2*d^2 := by
    have pu := (by linarith only [hd,large] : 0 ≤ u)
    linarith only [pow_le_pow_left₀ pu bound 2,sq_nonneg u,sq_nonneg v]
  constructor
  · rw [le_div_iff₀ px]
    exact (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 10*k*d)).trans
      ((by linarith only [congrArg (fun t => t*d^2) rate] : 10*k*d*(C*d) ≤ d^2/10).trans av)
  · rw [div_le_iff₀ py]
    linarith only [bv,mul_le_mul_of_nonneg_right hy hd.le]

theorem errors (T U Q P : E) {d : ℝ} (pC : 0 < C) (pk : 0 < k) (pd : 0 < d)
    (unit : ‖U‖ = 1) (near : ‖U-T‖ ≤ k/(8*C))
    (bound : ‖Q‖ ≤ C*d) (small : ‖P‖ ≤ k/16*d) :
    |inner ℝ U (Q-P)-inner ℝ T Q| ≤ k*d/4 := by
  apply (Pressure.bracket_error T U Q P unit).trans
  have e := mul_le_mul near bound (norm_nonneg Q) (by positivity)
  have f : k/(8*C)*(C*d) = k*d/8 := by field_simp
  linarith only [e,f,small,mul_pos pk pd]

theorem order (a : Away S N c) (pc : 0 < c) (A : Axis S N C) (pos : Positioned S)
    (big : 201 ≤ C) (pk : 0 < k) (sk : k ≤ 1) (rate : 100*C*k = 1)
    (t : Criterion S N k C dir) (step : 4*C^2 ≤ k*c*K)
    (hi : i ∈ S.M) (hj : j ∈ S.M) (gap : K*S.d i < S.d j)
    (hy : y ∈ j) (low : ‖S.Q j y‖ ≤ k/16*S.d i) :
    Gain dir (1+k/(C+1)) (β S N i) (β S N j) := by
  obtain ⟨x,hx,b,hdir⟩ := t.select i hi
  have pC : 0 < C := by linarith only [big]
  have d := S.positive_d i hi
  have q := (pos i hi x hx).trans (mul_le_mul_of_nonneg_right big d.le)
  have w := a.pos pc hi
  have w' := a.pos pc hj
  have sep : 4*C^2*S.d i ≤ k*‖S.W N j‖ := by
    linarith only [mul_le_mul_of_nonneg_right step d.le,
      mul_le_mul_of_nonneg_left gap.le (mul_pos pk pc).le,
      mul_le_mul_of_nonneg_left (a j hj) pk.le]
  obtain ⟨lo,up⟩ := penalty pk sk rate d w w' (A.horizontal hi) sep b q (norm_nonneg _) low
  have unit := a.unit pc hi
  have ez := errors (S.T N i) (S.T N i) _ _ pC pk d unit
    (by rw [sub_self,norm_zero]; positivity) q low
  have eu := errors (S.T N i) (S.T N j) _ _ pC pk d (a.unit pc hj) (t.near i hi j hj) q low
  have base : |inner ℝ (S.T N i) (S.Q i x)| ≤ C*S.d i :=
    (abs_real_inner_le_norm _ _).trans (by rwa [unit,one_mul])
  let D := (‖S.Q i x‖^2-‖S.Q j y‖^2)/2
  have scale (l : Finset S.label) (pw : 0 < ‖S.W N l‖) :
      β S N l*(D/‖S.W N l‖) = (S.Z N l)⁻¹*D := by
    rw [Sample.beta,div_eq_inv_mul, mul_assoc,mul_div_cancel₀ _ pw.ne']
  have p := A.pressure hi hx hj hy
  rw [Sample.split_view,Sample.split_view,mul_div_assoc] at p
  have cmp := Pressure.brackets _ _ _ _ (scale i w) (scale j w') p
  have h := Pressure.angle_order_linear d pC pk sk (a.view pc A hi) (a.view pc A hj)
    ez eu lo up base (by rw [add_sub_cancel,add_sub_cancel]; exact cmp)
  subst dir
  by_cases z : inner ℝ (S.T N i) (S.Q i x) ≤ k*S.d i
  · simpa only [Gain,decide_eq_true z,if_true] using h.1 z
  · simpa only [Gain,decide_eq_false z,Bool.false_eq_true,if_false] using h.2 (lt_of_not_ge z)

end Away
end Voronoi.Exponent.Nearest
