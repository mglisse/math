import Voronoi.Exponent.TestGraph
import Voronoi.Exponent.Mixed

/-!
# Numerical margins for the mixed projections

Use t = |w| throughout. The large station has size at least 3θt,
the small one at most θt/4. The scale of the offsets will be
the largest vertical difference along a tested edge.
-/

namespace Voronoi.Exponent.Mixed

open Height

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {N X : E} {C c η K ξ θ B t H : ℝ} {a b : Site E}

structure Ratios (C c η : ℝ) where
  big : 201 ≤ C
  pc : 0 < c
  low : c ≤ 1/100
  pos : 0 < η
  high : η ≤ 1/4
  B : ℝ
  θ : ℝ
  δ : ℝ
  bound : 1 ≤ B
  cap : C ≤ B*c
  pt : 0 < θ
  st : θ ≤ 1
  large : 4*θ*C ≤ η
  pd : 0 < δ
  sd : δ ≤ η
  small : δ ≤ θ/4*c

namespace Ratios

theorem exists_of (big : 201 ≤ C) (pc : 0 < c) (low : c ≤ 1/100) (pos : 0 < η)
    (high : η ≤ 1/4) : Nonempty (Ratios C c η) := by
  let θ := η/(4*C)
  have pC : 0 < C := by linarith only [big]
  have pt : 0 < θ := by unfold θ; positivity
  refine ⟨big,pc,low,pos,high,C/c,θ,min η (θ/4*c),?_,?_,pt,?_,?_,
    by positivity,min_le_left _ _,min_le_right _ _⟩
  · rw [le_div_iff₀ pc]; linarith only [big,low]
  · rw [div_mul_cancel₀ _ pc.ne']
  · unfold θ
    rw [div_le_iff₀ (by positivity)]
    linarith only [big,high]
  · unfold θ
    rw [mul_right_comm,mul_div_cancel₀ _ (by positivity)]

variable (r : Ratios C c η)

noncomputable def lower := r.θ^2/(8*r.B^2)
noncomputable def upper := 2*r.B^2/r.lower

theorem bpos : 0 < r.B := zero_lt_one.trans_le r.bound

theorem lower_pos : 0 < r.lower := by
  have := r.pt
  have := r.bpos
  unfold lower
  positivity

theorem lower_bd : 2*r.lower ≤ r.θ^2 := by
  have p := r.bpos
  rw [lower,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have w := one_le_pow₀ (n:=2) r.bound
  linarith only [mul_le_mul_of_nonneg_right w (sq_nonneg r.θ),sq_nonneg r.θ]

theorem upper_bd : 2 ≤ r.upper := by
  rw [upper,le_div_iff₀ r.lower_pos]
  linarith only [r.lower_bd,one_le_pow₀ (n:=2) r.bound,pow_le_one₀ r.pt.le r.st (n:=2)]

/-- ξ is a relative error for both the offset and the tilt,
with a separate absolute error for the direction vectors. -/
structure Fine (ξ : ℝ) : Prop where
  pos : 0 < ξ
  tiny : ξ ≤ 1/4
  linear : (1+r.B^2)*ξ ≤ r.θ/4
  quad : 32*ξ ≤ r.θ^2

theorem fine {u : ℝ} (p : 0 < u) : ∃ ξ, 0 < ξ ∧ ξ ≤ u ∧ r.Fine ξ := by
  let ξ := min u (min (1/4) (min (r.θ/4/(1+r.B^2)) (r.θ^2/32)))
  have := r.pt
  have pos : 0 < ξ := by unfold ξ; positivity
  have e : ξ ≤ 1/4 ∧ ξ ≤ r.θ/4/(1+r.B^2) ∧ ξ ≤ r.θ^2/32 := by
    simpa only [le_min_iff] using (show ξ ≤ min (1/4) (min (r.θ/4/(1+r.B^2)) (r.θ^2/32))
      from min_le_right _ _)
  exact ⟨ξ,pos,min_le_left _ _,pos,e.1,(le_div_iff₀' (by positivity)).mp e.2.1,
    by linarith only [e.2.2]⟩

theorem Fine.smaller {r : Ratios C c η} (d : r.Fine ξ) : ξ ≤ r.θ :=
  by linarith only [d.linear,r.pt,mul_nonneg (sq_nonneg r.B) d.pos.le]

end Ratios

noncomputable def rest (N X : E) (i : Site E) :=
  inner ℝ (h N i.p) (h N X) - ‖i.p‖^2/2

theorem decompose (unit : ‖N‖ = 1) (X : E) (i : Site E) :
    i.score X = z N X * z N i.p + rest N X i + i.station X ^ 2/2 := by
  rw [Site.score,rest,dot unit]
  ring

theorem rest_bound (unit : ‖N‖ = 1) (pt : 0 < t) (ht : ‖h N X‖ = t)
    (small : ‖a.p‖ ≤ ξ*t) (cap : ξ ≤ 1/4) (eps : 32*ξ ≤ θ^2) :
    |rest N X a| ≤ (θ*t)^2/16 := by
  have v := (abs_real_inner_le_norm (h N a.p) (h N X)).trans
    (mul_le_mul_of_nonneg_right ((h_bound unit _).trans small) (norm_nonneg _))
  rw [ht] at v
  have w : ‖a.p‖ ≤ t := small.trans
    (by linarith only [mul_le_mul_of_nonneg_right cap pt.le,pt])
  have b := mul_le_mul small w (norm_nonneg _) ((norm_nonneg _).trans small)
  unfold rest
  rw [abs_le]
  constructor <;> linarith only [b,(abs_le.mp v).1,(abs_le.mp v).2,
    mul_le_mul_of_nonneg_right eps (sq_nonneg t),sq_nonneg ‖a.p‖]

theorem station_large (big : 4*θ*t ≤ ‖a.foot X‖) (off : ‖a.p‖ ≤ ξ*t) (small : ξ ≤ θ)
    (pt : 0 < t) : 3*θ*t ≤ |a.station X| := by
  have e := norm_add_le a.p (a.station X • a.u)
  rw [norm_smul,Real.norm_eq_abs,a.unit,mul_one] at e
  change ‖a.foot X‖ ≤ _ at e
  linarith only [big,off,e,mul_le_mul_of_nonneg_right small pt.le]

end Voronoi.Exponent.Mixed
