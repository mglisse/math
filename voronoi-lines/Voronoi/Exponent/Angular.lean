import Voronoi.Exponent.Frame

/-!
# Order of the labels in the angular test

Quantitative version of (10)–(13) in EXPONENT.md. The transition
condition is used for directions and for offsets separately. The
argument is uniform down to arbitrarily small differences of sites.
-/

namespace Voronoi.Exponent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Frame

/-- Stable away from cancellation of the two indicated components. -/
def Stable (f : Frame E) (v : E) (t : ℝ) : Prop :=
  |inner ℝ v f.N| + t * |inner ℝ v f.T| ≤ 2*|inner ℝ v f.N + t * inner ℝ v f.T|

variable {f : Frame E} {t x σ : ℝ} {v : E}

theorem stable_of_separated (pt : 0 ≤ t)
    (sep : 10*|inner ℝ v f.N| ≤ t*|inner ℝ v f.T| ∨
      10*t*|inner ℝ v f.T| ≤ |inner ℝ v f.N|) : f.Stable v t := by
  let a := inner ℝ v f.N
  let b := t * inner ℝ v f.T
  have ha : |a| ≤ |a+b|+|b| := by simpa using abs_sub (a+b) b
  have hb : |b| ≤ |a+b|+|a| := by simpa using abs_sub (a+b) a
  unfold a b at ha hb
  rw [abs_mul,abs_of_nonneg pt] at ha hb
  unfold Stable
  rcases sep with h|h
  · linarith only [h,hb,abs_nonneg (inner ℝ v f.N)]
  · linarith only [h,ha,mul_nonneg pt (abs_nonneg (inner ℝ v f.T))]

theorem Stable.resolve (h : f.Stable v t) (pt : 0 ≤ t) (ht : t ≤ 1) (hx : |x| ≤ t/2) :
    t*‖v‖ ≤ 2*|inner ℝ v (f.V t x)| + 2*t*|inner ℝ v f.e| := by
  have hd := abs_sub (inner ℝ v (f.V t x)) (x * inner ℝ v f.e)
  rw [dotV,add_sub_cancel_right,abs_mul] at hd
  rw [dotV]
  unfold Stable at h
  linarith only [h,hd,mul_le_mul_of_nonneg_left (f.norm_bound v) pt,
    mul_le_mul_of_nonneg_right ht (abs_nonneg (inner ℝ v f.N)),
    mul_le_mul_of_nonneg_right hx (abs_nonneg (inner ℝ v f.e))]

end Frame

namespace Angular

variable {f : Frame E} {i j : Site E} {σ ρ t x : ℝ}

/-- The two sites are nearly parallel to e, with even smaller N-tilt. -/
structure Small (f : Frame E) (i : Site E) (σ t : ℝ) : Prop where
  near : ‖i.u-f.e‖ ≤ σ
  tilt : |inner ℝ i.u f.N| ≤ σ*t

structure Window (σ t x : ℝ) : Prop where
  pos : 0 ≤ σ
  tiny : σ ≤ 1/1000
  pt : 0 < t
  ht : t ≤ 1
  bound : |x| ≤ σ*t

theorem Window.half (w : Window σ t x) : |x| ≤ t/2 := by
  exact w.bound.trans (by linarith only [mul_le_mul_of_nonneg_right w.tiny w.pt.le,w.pt])

theorem Small.horizontal (hi : Small f i σ t) : |inner ℝ i.u f.T| ≤ σ := by
  have h := abs_real_inner_le_norm (i.u-f.e) f.T
  rw [inner_sub_left,f.eT,sub_zero,f.normT,mul_one] at h
  exact h.trans hi.near

theorem Small.atV (hi : Small f i σ t) (pt : 0 ≤ t) (hx : |x| ≤ σ*t) :
    |inner ℝ i.u (f.V t x)| ≤ 3*σ*t := by
  have he := abs_real_inner_le_norm i.u f.e
  rw [i.unit,f.norme,one_mul] at he
  rw [f.dotV]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_of_nonneg pt]
  linarith only [hi.tilt,mul_le_mul_of_nonneg_left hi.horizontal pt,
    mul_le_mul_of_nonneg_left he (abs_nonneg x),hx]

theorem Small.station (hi : Small f i σ t) (pt : 0 ≤ t) (hx : |x| ≤ σ*t)
    (pr : 0 ≤ ρ) : |i.station (ρ • f.V t x)| ≤ 3*σ*ρ*t := by
  rw [Site.station,real_inner_smul_right,abs_mul,abs_of_nonneg pr]
  linarith only [mul_le_mul_of_nonneg_left (hi.atV pt hx) pr]

theorem Small.foot (hi : Small f i σ t) (pt : 0 ≤ t) (hx : |x| ≤ σ*t)
    (pr : 0 ≤ ρ) (off : ‖i.p‖ ≤ σ*ρ*t) : ‖i.foot (ρ • f.V t x)‖ ≤ 4*σ*ρ*t := by
  unfold Site.foot Site.atStation
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,i.unit,mul_one]
  linarith only [off,hi.station pt hx pr]

/-- The e-component of a unit-direction difference gains a factor σ. -/
theorem du_e (hi : Small f i σ t) (hj : Small f j σ t) :
    |inner ℝ (i.u-j.u) f.e| ≤ σ*‖i.u-j.u‖ := by
  have bound (k : Site E) (hk : Small f k σ t) :
      |inner ℝ (i.u-j.u) (k.u-f.e)| ≤ ‖i.u-j.u‖*σ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hk.near (norm_nonneg _))
  have a := abs_le.mp (bound i hi)
  have b := abs_le.mp (bound j hj)
  rw [inner_sub_right,inner_sub_left,i.direction_sq] at a
  rw [inner_sub_right,inner_sub_left,j.direction_sq,real_inner_comm j.u i.u] at b
  rw [abs_le]
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

theorem dp_e (hj : Small f j σ t) :
    |inner ℝ (i.p-j.p) f.e| ≤ σ*‖i.p-j.p‖ + ‖i.u-j.u‖ * ‖i.p‖ := by
  have a := (abs_real_inner_le_norm (i.p-j.p) (j.u-f.e)).trans
    (mul_le_mul_of_nonneg_left hj.near (norm_nonneg _))
  have b := abs_real_inner_le_norm i.p (i.u-j.u)
  rw [inner_sub_right,inner_sub_left,j.orth,sub_zero] at a
  rw [inner_sub_right,i.orth] at b
  rw [abs_le] at a b ⊢
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

/-- Quantitative lower bound for B. -/
theorem spread (hi : Small f i σ t) (hj : Small f j σ t) (w : Window σ t x)
    (stable : f.Stable (i.u-j.u) t) :
    t*‖i.u-j.u‖ ≤ 3*|inner ℝ (i.u-j.u) (f.V t x)| := by
  have he := (du_e hi hj).trans (mul_le_mul_of_nonneg_right w.tiny (norm_nonneg _))
  linarith only [stable.resolve w.pt.le w.ht w.half,mul_le_mul_of_nonneg_left he w.pt.le,
    mul_nonneg w.pt.le (norm_nonneg (i.u-j.u))]

theorem distinct (hi : Small f i σ t) (hj : Small f j σ t) (w : Window σ t x)
    (stable : f.Stable (i.u-j.u) t) (ne : i.u ≠ j.u) :
    inner ℝ (i.u-j.u) (f.V t x) ≠ 0 := by
  have h := spread hi hj w stable
  have p := mul_pos w.pt (norm_pos_iff.mpr (sub_ne_zero.mpr ne))
  intro e
  rw [e,abs_zero,mul_zero] at h
  exact p.not_ge h

/-- Formula (13) with the quadratic term written as a product of the
direction difference and the sum of the two stations. -/
theorem gap_identity (i j : Site E) (V : E) (pr : 0 < ρ) :
    (i.score (ρ • V) - j.score (ρ • V)) / ρ =
      inner ℝ (i.p-j.p) V - (‖i.p‖^2-‖j.p‖^2)/(2*ρ)
      + inner ℝ (i.u-j.u) V * (i.station (ρ • V)+j.station (ρ • V))/2 := by
  simp only [Site.score,Site.station,real_inner_smul_right,inner_sub_left]
  field_simp
  ring

theorem norm_term (pr : 0 < ρ) (pi : ‖i.p‖ ≤ σ*ρ*t) (pj : ‖j.p‖ ≤ σ*ρ*t) :
    |(‖i.p‖^2-‖j.p‖^2)/(2*ρ)| ≤ σ*t*‖i.p-j.p‖ := by
  rw [sq_sub_sq,abs_div,abs_mul,abs_of_pos (show 0 < 2*ρ by positivity),
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),div_le_iff₀ (by positivity)]
  have sum : ‖i.p‖ + ‖j.p‖ ≤ 2*σ*ρ*t := by linarith
  linarith only [mul_le_mul sum (abs_norm_sub_norm_le i.p j.p) (abs_nonneg _)
    ((add_nonneg (norm_nonneg _) (norm_nonneg _)).trans sum)]

theorem gap_bound (hi : Small f i σ t) (hj : Small f j σ t) (w : Window σ t x)
    (pr : 0 < ρ) (pi : ‖i.p‖ ≤ σ*ρ*t) (pj : ‖j.p‖ ≤ σ*ρ*t) :
    |(i.score (ρ • f.V t x) - j.score (ρ • f.V t x)) / ρ
      - inner ℝ (i.p-j.p) (f.V t x)| ≤
    σ*t*‖i.p-j.p‖ + 3*σ*ρ*t*|inner ℝ (i.u-j.u) (f.V t x)| := by
  have sum := (abs_add_le _ _).trans
    (add_le_add (hi.station w.pt.le w.bound pr.le) (hj.station w.pt.le w.bound pr.le))
  rw [gap_identity i j _ pr,show ∀ a b c : ℝ, a-b+c-a = c-b by intros; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [norm_term pr pi pj,
    mul_le_mul_of_nonneg_left sum (abs_nonneg (inner ℝ (i.u-j.u) (f.V t x)))]

/-- At a zero of a comparison, the offset difference is smaller than
the main station difference by a factor at most 16σ. -/
theorem offset (hi : Small f i σ t) (hj : Small f j σ t) (w : Window σ t x)
    (pr : 0 < ρ) (pi : ‖i.p‖ ≤ σ*ρ*t) (pj : ‖j.p‖ ≤ σ*ρ*t)
    (su : f.Stable (i.u-j.u) t) (sp : f.Stable (i.p-j.p) t)
    (tie : i.score (ρ • f.V t x) = j.score (ρ • f.V t x)) :
    ‖i.p-j.p‖ ≤ 16*σ*ρ*|inner ℝ (i.u-j.u) (f.V t x)| := by
  have a := gap_bound hi hj w pr pi pj
  rw [tie,sub_self,zero_div,zero_sub,abs_neg] at a
  have b := dp_e (i:=i) hj
  have scale := mul_le_mul_of_nonneg_left (spread hi hj w su) (mul_nonneg w.pos pr.le)
  have pe : |inner ℝ (i.p-j.p) f.e| ≤
      σ*‖i.p-j.p‖ + 3*σ*ρ*|inner ℝ (i.u-j.u) (f.V t x)| := by
    linarith only [b,scale,mul_le_mul_of_nonneg_left pi (norm_nonneg (i.u-j.u))]
  have m := sp.resolve w.pt.le w.ht w.half
  apply le_of_mul_le_mul_left _ w.pt
  linarith only [a,m,mul_le_mul_of_nonneg_left pe w.pt.le,
    mul_le_mul_of_nonneg_right w.tiny (mul_nonneg w.pt.le (norm_nonneg (i.p-j.p))),
    mul_nonneg w.pt.le (norm_nonneg (i.p-j.p))]

/-- No tie is needed for this estimate on the foot difference. -/
theorem chord (hi : Small f i σ t) (hj : Small f j σ t) (w : Window σ t x)
    (pr : 0 < ρ) (su : f.Stable (i.u-j.u) t) :
    ‖(i.foot (ρ • f.V t x) - j.foot (ρ • f.V t x)) -
      (ρ * inner ℝ (i.u-j.u) (f.V t x)) • f.e‖ ≤
      ‖i.p-j.p‖ + 10*σ*ρ*|inner ℝ (i.u-j.u) (f.V t x)| := by
  let V := f.V t x
  let X := ρ • V
  have id : i.station X - j.station X = ρ * inner ℝ (i.u-j.u) V := by
    simp only [Site.station,X,inner_sub_left,real_inner_smul_right]
    ring
  have eq : (i.foot X - j.foot X) - (ρ * inner ℝ (i.u-j.u) V) • f.e =
      (i.p-j.p) + (ρ * inner ℝ (i.u-j.u) V) • (i.u-f.e) + j.station X • (i.u-j.u) := by
    rw [← id]
    unfold Site.foot Site.atStation
    module
  rw [eq]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_pos pr]
  have scale := mul_le_mul_of_nonneg_left (spread hi hj w su) (mul_nonneg w.pos pr.le)
  unfold X V
  linarith only [mul_le_mul_of_nonneg_left hi.near
    (mul_nonneg pr.le (abs_nonneg (inner ℝ (i.u-j.u) (f.V t x)))),
    mul_le_mul_of_nonneg_right (hj.station w.pt.le w.bound pr.le) (norm_nonneg (i.u-j.u)),
    scale]

/-- At every comparison zero the ordered chord lies in a fixed cone. -/
theorem cone (hi : Small f i σ t) (hj : Small f j σ t) (w : Window σ t x)
    (pr : 0 < ρ) (pi : ‖i.p‖ ≤ σ*ρ*t) (pj : ‖j.p‖ ≤ σ*ρ*t)
    (su : f.Stable (i.u-j.u) t) (sp : f.Stable (i.p-j.p) t)
    (order : 0 < inner ℝ (i.u-j.u) (f.V t x))
    (tie : i.score (ρ • f.V t x) = j.score (ρ • f.V t x)) :
    ∃ r : ℝ, 0 < r ∧
    ‖(i.foot (ρ • f.V t x) - j.foot (ρ • f.V t x)) - r • f.e‖ ≤ r/4 := by
  refine ⟨_,mul_pos pr order, ?_⟩
  have a := chord hi hj w pr su
  have b := offset hi hj w pr pi pj su sp tie
  rw [abs_of_pos order] at a b
  linarith only [a,b,mul_le_mul_of_nonneg_right w.tiny (mul_pos pr order).le,
    mul_pos pr order]

theorem oriented (hi : Small f i σ t) (hj : Small f j σ t) (w : Window σ t x)
    (pr : 0 < ρ) (pi : ‖i.p‖ ≤ σ*ρ*t) (pj : ‖j.p‖ ≤ σ*ρ*t)
    (su : f.Stable (i.u-j.u) t) (sp : f.Stable (i.p-j.p) t)
    (order : 0 < inner ℝ (i.u-j.u) (f.V t x))
    (tie : i.score (ρ • f.V t x) = j.score (ρ • f.V t x))
    {v : E} (hv : ‖v-f.e‖ ≤ 1/4) :
    0 < inner ℝ (i.foot (ρ • f.V t x) - j.foot (ρ • f.V t x)) v := by
  obtain ⟨r,prio,h⟩ := cone hi hj w pr pi pj su sp order tie
  exact acute_cones f.norme prio (by norm_num : (0:ℝ) < 1) h (by simpa using hv)

end Angular

end Voronoi.Exponent
