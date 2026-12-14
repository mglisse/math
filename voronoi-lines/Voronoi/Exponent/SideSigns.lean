import Voronoi.Exponent.Middle

/-!
# Side signs in the comparable-height angular test

At each t, two opposite signs at the witnesses force the leading
offset term to be small. The gap then has strict opposite signs at
the two boundaries of a narrow chart for *all* intermediate heights.
No derivative estimate away from zeros is required.
-/

namespace Voronoi.Exponent.Angular

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : Frame E} {i j : Site E} {L U α δ ρ t x : ℝ}

/-- The inner width δ controls the data. The larger width 100α holds
the part of the bisector on which the flow is run. -/
structure Scales (L U δ α : ℝ) : Prop where
  low : 0 < L
  ord : L ≤ U
  pos : 0 < δ
  le : δ ≤ α
  thin : α ≤ η
  ratio : δ*U ≤ α*L
  budget : 10000*α*U ≤ L

theorem Scales.ap (s : Scales L U δ α) : 0 < α := s.pos.trans_le s.le

theorem Scales.up (s : Scales L U δ α) : 0 < U := s.low.trans_le s.ord

theorem Scales.wide (s : Scales L U δ α) : 100*α ≤ σ₀ := by
  have h := s.thin
  unfold η at h
  unfold σ₀
  linarith

theorem Scales.scale (s : Scales L U δ α) (hr : L ≤ ρ) : δ*U ≤ α*ρ :=
  s.ratio.trans (mul_le_mul_of_nonneg_left hr s.ap.le)

/-- Assumptions at a single angular coordinate t, across a full
height interval. -/
structure Pair (f : Frame E) (i j : Site E) (L U δ α t : ℝ) : Prop extends Scales L U δ α where
  pt : 0 < t
  ht : t ≤ 1
  si : Small f i δ t
  sj : Small f j δ t
  pi : ‖i.p‖ ≤ δ*L*t
  pj : ‖j.p‖ ≤ δ*L*t
  su : f.Stable (i.u-j.u) t
  sp : f.Stable (i.p-j.p) t
  order : 0 < inner ℝ (i.u-j.u) (f.V t 0)

noncomputable def lead (f : Frame E) (i j : Site E) (t : ℝ) :=
  inner ℝ (i.u-j.u) (f.V t 0)

noncomputable def bias (f : Frame E) (i j : Site E) (t : ℝ) :=
  inner ℝ (i.p-j.p) (f.V t 0)

noncomputable def gap (f : Frame E) (i j : Site E) (ρ t x : ℝ) :=
  (i.score (ρ • f.V t x) - j.score (ρ • f.V t x)) / ρ

theorem expand_v (f : Frame E) (v : E) (t x : ℝ) :
    inner ℝ v (f.V t x) = inner ℝ v (f.V t 0) + x * inner ℝ v f.e := by
  rw [f.dotV,f.dotV,zero_mul,add_zero]

namespace Pair

variable (h : Pair f i j L U δ α t)
include h

theorem leadpos : 0 < lead f i j t := h.order

theorem wt (hx : |x| ≤ δ*t) : Window δ t x :=
  ⟨h.toScales.pos.le,(h.le.trans h.thin).trans (by norm_num [η]),h.pt,h.ht,hx⟩

theorem at_height (hr : L ≤ ρ) : ‖i.p‖ ≤ δ*ρ*t ∧ ‖j.p‖ ≤ δ*ρ*t := by
  have g := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr h.toScales.pos.le) h.pt.le
  exact ⟨h.pi.trans g,h.pj.trans g⟩

theorem spread₀ : t*‖i.u-j.u‖ ≤ 3*lead f i j t := by
  have h₀ : |(0:ℝ)| ≤ δ*t := by rw [abs_zero]; exact mul_nonneg h.toScales.pos.le h.pt.le
  have s := spread h.si h.sj (h.wt h₀) h.su
  rw [abs_of_pos h.order] at s
  exact s

theorem factor (hx : |x| ≤ σ₀*t) :
    lead f i j t/2 ≤ inner ℝ (i.u-j.u) (f.V t x) ∧
    |inner ℝ (i.u-j.u) (f.V t x)| ≤ 2*lead f i j t := by
  have de := abs_real_inner_le_norm (i.u-j.u) f.e
  rw [f.norme,mul_one] at de
  have a : |x * inner ℝ (i.u-j.u) f.e| ≤ σ₀*t*‖i.u-j.u‖ := by
    rw [abs_mul]
    exact mul_le_mul hx de (abs_nonneg _) ((abs_nonneg _).trans hx)
  rw [expand_v,abs_le]
  rw [abs_le] at a
  unfold σ₀ at a
  change lead f i j t/2 ≤ lead f i j t + _ ∧ -(2*lead f i j t) ≤ lead f i j t + _ ∧
    lead f i j t + _ ≤ 2*lead f i j t
  constructor
  · linarith only [a.1,h.spread₀,h.leadpos]
  · constructor <;> linarith only [a.1,a.2,h.spread₀,h.leadpos]

theorem approximation (hr : ρ ∈ Icc L U) (hx : |x| ≤ δ*t) :
    |gap f i j ρ t x - bias f i j t| ≤
      2*δ*t*‖i.p-j.p‖ + 6*δ*U*t*lead f i j t := by
  have pr := h.low.trans_le hr.1
  have w := h.wt hx
  obtain ⟨pi,pj⟩ := h.at_height hr.1
  have hi := gap_bound h.si h.sj w pr pi pj
  have dd : |x * inner ℝ (i.p-j.p) f.e| ≤ δ*t*‖i.p-j.p‖ := by
    have d := abs_real_inner_le_norm (i.p-j.p) f.e
    rw [f.norme,mul_one] at d
    rw [abs_mul]
    exact mul_le_mul hx d (abs_nonneg _) ((abs_nonneg _).trans hx)
  have he := (h.factor (hx.trans (mul_le_mul_of_nonneg_right w.tiny h.pt.le))).2
  have bound : 3*δ*ρ*t*|inner ℝ (i.u-j.u) (f.V t x)| ≤ 6*δ*U*t*lead f i j t := by
    have a := mul_le_mul hr.2 he (abs_nonneg _) h.toScales.up.le
    linarith only [mul_le_mul_of_nonneg_left a (mul_nonneg h.toScales.pos.le h.pt.le)]
  rw [expand_v f (i.p-j.p)] at hi
  unfold gap bias
  rw [abs_le] at hi dd ⊢
  constructor <;> linarith only [hi.1,hi.2,dd.1,dd.2,bound]

/-- The leading term independent of height is controlled by one
positive and one negative test, at possibly different abscissae. -/
theorem squeeze {r s u v : ℝ} (hr : r ∈ Icc L U) (hu : |u| ≤ δ*t)
    (hs : s ∈ Icc L U) (hv : |v| ≤ δ*t)
    (plus : 0 < gap f i j r t u) (minus : gap f i j s t v < 0) :
    |bias f i j t| ≤ 2*δ*t*‖i.p-j.p‖ + 6*δ*U*t*lead f i j t := by
  have a := abs_le.mp (h.approximation hr hu)
  have b := abs_le.mp (h.approximation hs hv)
  rw [abs_le]
  constructor <;> linarith only [a.2,b.1,plus,minus]

theorem offsets
    (hb : |bias f i j t| ≤ 2*δ*t*‖i.p-j.p‖ + 6*δ*U*t*lead f i j t) :
    ‖i.p-j.p‖ ≤ 20*δ*U*lead f i j t := by
  have m := h.sp.resolve h.pt.le h.ht (x:=0) (by rw [abs_zero]; linarith only [h.pt])
  have dp := dp_e (i:=i) h.sj
  have pi : ‖i.p‖ ≤ δ*U*t := (h.at_height h.ord).1
  have pe : |inner ℝ (i.p-j.p) f.e| ≤ δ*‖i.p-j.p‖ + 3*δ*U*lead f i j t := by
    linarith only [dp,mul_le_mul_of_nonneg_left h.spread₀ (mul_nonneg h.pos.le h.toScales.up.le),
      mul_le_mul_of_nonneg_left pi (norm_nonneg (i.u-j.u))]
  have small : δ ≤ 1/1000 := (h.le.trans h.thin).trans (by norm_num [η])
  unfold bias at hb
  apply le_of_mul_le_mul_left _ h.pt
  linarith only [hb,m,mul_le_mul_of_nonneg_left pe h.pt.le,
    mul_le_mul_of_nonneg_right small (mul_nonneg h.pt.le (norm_nonneg (i.p-j.p))),
    mul_nonneg h.pt.le (norm_nonneg (i.p-j.p))]

theorem narrow_bias
    (hb : |bias f i j t| ≤ 2*δ*t*‖i.p-j.p‖ + 6*δ*U*t*lead f i j t) :
    |bias f i j t| ≤ 7*δ*U*t*lead f i j t := by
  have m := h.offsets hb
  have small : δ ≤ 1/1000 := (h.le.trans h.thin).trans (by norm_num [η])
  linarith only [hb,mul_le_mul_of_nonneg_left m h.pt.le,
    mul_le_mul_of_nonneg_right small (mul_nonneg h.pt.le (norm_nonneg (i.p-j.p))),
    mul_nonneg h.pt.le (norm_nonneg (i.p-j.p))]

theorem small_constant
    (hb : |bias f i j t| ≤ 2*δ*t*‖i.p-j.p‖ + 6*δ*U*t*lead f i j t)
    (hr : L ≤ ρ) (hx : |x| ≤ σ₀*t) :
    |inner ℝ (i.p-j.p) (f.V t x) - (‖i.p‖^2-‖j.p‖^2)/(2*ρ)| ≤
      8*α*ρ*t*lead f i j t := by
  obtain ⟨pi,pj⟩ := h.at_height hr
  have a := norm_term (h.low.trans_le hr) pi pj
  have d := abs_real_inner_le_norm (i.p-j.p) f.e
  rw [f.norme,mul_one] at d
  have e : |x*inner ℝ (i.p-j.p) f.e| ≤ σ₀*t*‖i.p-j.p‖ := by
    rw [abs_mul]
    exact mul_le_mul hx d (abs_nonneg _) ((abs_nonneg _).trans hx)
  have m := h.offsets hb
  have g := h.narrow_bias hb
  have small : δ ≤ 1/1000 := (h.le.trans h.thin).trans (by norm_num [η])
  unfold bias at g
  unfold σ₀ at e
  rw [expand_v]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  linarith only [a,e,g,mul_le_mul_of_nonneg_left m h.pt.le,
    mul_le_mul_of_nonneg_right small (mul_nonneg h.pt.le (norm_nonneg (i.p-j.p))),
    mul_nonneg h.pt.le (norm_nonneg (i.p-j.p)),mul_le_mul_of_nonneg_right
      (h.toScales.scale hr) (mul_nonneg h.pt.le h.leadpos.le)]

theorem station_error {k : Site E} (hk : Small f k δ t)
    (hr : L ≤ ρ) (hx : |x| ≤ σ₀*t) :
    |k.station (ρ • f.V t x) - ρ*x| ≤ 3*α*ρ*t := by
  have he := (abs_real_inner_le_norm (k.u-f.e) f.e).trans
    (mul_le_mul_of_nonneg_right hk.near (norm_nonneg _))
  rw [inner_sub_left,f.ee,f.norme,mul_one] at he
  have d : |x * (inner ℝ k.u f.e - 1)| ≤ t*δ := by
    have le : |x| ≤ t := by unfold σ₀ at hx; linarith only [hx,h.pt]
    rw [abs_mul]
    exact mul_le_mul le he (abs_nonneg _) h.pt.le
  have g : |inner ℝ k.u (f.V t x) - x| ≤ 3*α*t := by
    rw [f.dotV,add_sub_assoc,show ∀ a b : ℝ, a*b-a = a*(b-1) by intros; ring]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) d).trans ?_)
    rw [abs_mul,abs_of_pos h.pt]
    linarith only [hk.tilt,mul_le_mul_of_nonneg_left hk.horizontal h.pt.le,
      mul_le_mul_of_nonneg_right h.le h.pt.le]
  have pr := h.low.trans_le hr
  rw [Site.station,real_inner_smul_right,← mul_sub,abs_mul,abs_of_pos pr]
  linarith only [mul_le_mul_of_nonneg_left g pr.le]

/-- At every height the bisector is strictly away from both sides. -/
theorem boundaries
    (hb : |bias f i j t| ≤ 2*δ*t*‖i.p-j.p‖ + 6*δ*U*t*lead f i j t)
    (hr : L ≤ ρ) :
    gap f i j ρ t (-(100*α*t)) < 0 ∧ 0 < gap f i j ρ t (100*α*t) := by
  have pr := h.low.trans_le hr
  have pa := h.toScales.ap
  have pw : 0 < 100*α*t := mul_pos (mul_pos (by norm_num) pa) h.pt
  have hp : |100*α*t| ≤ σ₀*t := by
    rw [abs_of_pos pw]
    exact mul_le_mul_of_nonneg_right h.toScales.wide h.pt.le
  have hn : |-(100*α*t)| ≤ σ₀*t := by rw [abs_neg]; exact hp
  have pos := mul_pos (mul_pos (mul_pos pa pr) h.pt) h.leadpos
  unfold gap
  rw [gap_identity i j _ pr,gap_identity i j _ pr]
  constructor
  · have a := (abs_le.mp (h.station_error h.si hr hn)).2
    have b := (abs_le.mp (h.station_error h.sj hr hn)).2
    have c := (abs_le.mp (h.small_constant hb hr hn)).2
    have d := (h.factor hn).1
    have dp := (show 0 < lead f i j t / 2 by exact half_pos h.leadpos).trans_le d
    linarith only [c,pos,mul_le_mul_of_nonneg_left a dp.le,
      mul_le_mul_of_nonneg_left b dp.le,
      mul_le_mul_of_nonneg_right d (mul_pos (mul_pos pa pr) h.pt).le]
  · have a := (abs_le.mp (h.station_error h.si hr hp)).1
    have b := (abs_le.mp (h.station_error h.sj hr hp)).1
    have c := (abs_le.mp (h.small_constant hb hr hp)).1
    have d := (h.factor hp).1
    have dp := (show 0 < lead f i j t / 2 by exact half_pos h.leadpos).trans_le d
    linarith only [c,pos,mul_le_mul_of_nonneg_left a dp.le,
      mul_le_mul_of_nonneg_left b dp.le,
      mul_le_mul_of_nonneg_right d (mul_pos (mul_pos pa pr) h.pt).le]

end Pair

end Voronoi.Exponent.Angular
