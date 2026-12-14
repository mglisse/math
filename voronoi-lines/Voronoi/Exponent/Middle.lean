import Voronoi.Exponent.Angular
import Voronoi.Exponent.NormalRay

/-!
# The angular test at unequal heights

This module deduces (15) from strict loss at one point and a continuous
family of weak wins, including matching the projected normal and
keeping the whole station segment inside the enlarged chart.
-/

namespace Voronoi.Exponent.Angular

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : Frame E} {i j c : Site E} {θ t x ρ : ℝ}

noncomputable abbrev η : ℝ := 1/1000000
noncomputable abbrev σ₀ : ℝ := 1/1000

/-- An oriented comparison on the expanded parameter interval. -/
structure Higher (f : Frame E) (i j : Site E) (θ : ℝ) : Prop where
  si : Small f i η θ
  sj : Small f j η θ
  su : ∀ t ∈ Icc (θ/4) (4*θ), f.Stable (i.u-j.u) t
  sp : ∀ t ∈ Icc (θ/4) (4*θ), f.Stable (i.p-j.p) t
  order : 0 < inner ℝ (i.u-j.u) (f.V θ 0)

theorem enlarge (hi : Small f i η θ) (pos : 0 < θ) (ht : θ/4 ≤ t) :
    Small f i σ₀ t := by
  refine ⟨hi.near.trans (by norm_num [η,σ₀]),hi.tilt.trans ?_⟩
  unfold η σ₀
  linarith

/-- The order at just one reference direction suffices. -/
theorem Higher.all (h : Higher f i j θ) (pos : 0 < θ) (size : 4*θ ≤ 1)
    (ht : t ∈ Icc (θ/4) (4*θ)) (hx : |x| ≤ σ₀*t) :
    0 < inner ℝ (i.u-j.u) (f.V t x) := by
  let g (s : ℝ) := inner ℝ (i.u-j.u) (f.V ((1-s)*θ+s*t) (s*x))
  have start : 0 < g 0 := by simpa [g] using h.order
  have ne : i.u ≠ j.u := by
    intro e
    have d := h.order
    rw [e,sub_self,inner_zero_left] at d
    exact lt_irrefl _ d
  by_contra! hneg
  have last : g 1 ≤ 0 := by simpa [g] using hneg
  have cg : ContinuousOn g (Icc 0 1) := by
    unfold g Frame.V
    fun_prop
  obtain ⟨s,hs,hg⟩ := intermediate_value_Icc' (zero_le_one' ℝ) cg ⟨last,start.le⟩
  let u := (1-s)*θ+s*t
  have l : θ/4 ≤ u := by
    unfold u
    linarith only [mul_le_mul_of_nonneg_left ht.1 hs.1,
      mul_nonneg (sub_nonneg.mpr hs.2) pos.le]
  have r : u ≤ 4*θ := by
    unfold u
    linarith only [mul_le_mul_of_nonneg_left ht.2 hs.1,
      mul_nonneg (sub_nonneg.mpr hs.2) pos.le]
  have hxu : |s*x| ≤ σ₀*u := by
    rw [abs_mul,abs_of_nonneg hs.1]
    unfold u
    linarith only [mul_le_mul_of_nonneg_left hx hs.1,mul_nonneg
      (show 0 ≤ σ₀ by norm_num [σ₀]) (mul_nonneg (sub_nonneg.mpr hs.2) pos.le)]
  have w : Window σ₀ u (s*x) :=
    ⟨by norm_num [σ₀], le_rfl, by linarith, r.trans size, hxu⟩
  exact distinct (enlarge h.si pos l) (enlarge h.sj pos l) w (h.su u ⟨l,r⟩) ne hg

/-- Chart constraints for the selected witnesses. The extra angular
margin is reserved for moving the station. -/
structure Selected (f : Frame E) (c : Site E) (θ ρ t x : ℝ) : Prop where
  pt : 0 < θ
  size : 4*θ ≤ 1
  time : t ∈ Icc (θ/2) (2*θ)
  pr : 0 < ρ
  small : Small f c η θ
  off : ‖c.p‖ ≤ η*ρ*t
  width : |x| ≤ η*t

namespace Selected

variable (h : Selected f c θ ρ t x)
include h

theorem positive : 0 < t := by linarith only [h.pt,h.time.1]

theorem upper : t ≤ 1 := by linarith only [h.time.2,h.size,h.pt]

theorem station : |c.station (ρ • f.V t x)| ≤ ρ*t/100000 := by
  have sc : Small f c (2*η) t :=
    ⟨h.small.near.trans (by norm_num [η]), h.small.tilt.trans
      (by unfold η; linarith only [h.time.1])⟩
  have pos := h.positive
  have a := sc.station pos.le (h.width.trans (by unfold η; linarith only [pos])) h.pr.le
  unfold η at a
  linarith only [a,mul_pos h.pr pos]

theorem foot : ‖c.foot (ρ • f.V t x)‖ ≤ ρ*t/1000 := by
  unfold Site.foot Site.atStation
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,c.unit,mul_one]
  have a := h.off
  unfold η at a
  linarith only [a,h.station,mul_pos h.pr h.positive]

theorem height :
    9*ρ/10 ≤ inner ℝ (c.residual (ρ • f.V t x)) f.N ∧
    inner ℝ (c.residual (ρ • f.V t x)) f.N ≤ 11*ρ/10 := by
  have a := abs_real_inner_le_norm (c.foot (ρ • f.V t x)) f.N
  rw [f.normN,mul_one] at a
  have b := abs_le.mp (a.trans h.foot)
  rw [Site.residual,inner_sub_left,real_inner_smul_left,f.VN,mul_one]
  constructor <;> linarith only [b.1,b.2,mul_le_mul_of_nonneg_left h.upper h.pr.le,h.pr]

theorem npos : 0 < inner ℝ (c.residual (ρ • f.V t x)) f.N := by
  linarith only [h.height.1,h.pr]

theorem ratio :
    3*t/4 ≤ f.slope (c.residual (ρ • f.V t x)) ∧
    f.slope (c.residual (ρ • f.V t x)) ≤ 5*t/4 := by
  have a := abs_real_inner_le_norm (c.foot (ρ • f.V t x)) f.T
  rw [f.normT,mul_one] at a
  have b := abs_le.mp (a.trans h.foot)
  have tt : ρ*t - inner ℝ (c.foot (ρ • f.V t x)) f.T =
      inner ℝ (c.residual (ρ • f.V t x)) f.T := by
    rw [Site.residual,inner_sub_left,real_inner_smul_left,f.VT]
  unfold Frame.slope
  rw [le_div_iff₀ h.npos,div_le_iff₀ h.npos]
  constructor <;> linarith only [b.1,b.2,tt,
    mul_le_mul_of_nonneg_left h.height.1 h.positive.le,
    mul_le_mul_of_nonneg_left h.height.2 h.positive.le,mul_pos h.pr h.positive]

end Selected

variable {r y : ℝ} {a b : Site E}

/-- Match the normal of X inside the interval on which the second
selection exists. No monotonicity of that selection is needed. -/
theorem match_normal (h : Selected f c θ r θ y)
    (R W : ℝ → ℝ)
    (contR : ContinuousOn R (Icc (θ/2) (2*θ)))
    (contW : ContinuousOn W (Icc (θ/2) (2*θ)))
    (sel : ∀ t ∈ Icc (θ/2) (2*θ), Selected f c θ (R t) t (W t))
    (large : ∀ t ∈ Icc (θ/2) (2*θ), 4*r ≤ R t) :
    ∃ t ∈ Icc (θ/2) (2*θ), ∃ k : ℝ, 1 ≤ k ∧
      c.residual (R t • f.V t (W t)) = k • c.residual (r • f.V θ y) := by
  let X := r • f.V θ y
  let g (t : ℝ) := c.residual (R t • f.V t (W t))
  have hg : ContinuousOn g (Icc (θ/2) (2*θ)) := by
    unfold g Site.residual Site.foot Site.atStation Site.station Frame.V
    fun_prop
  have hc : ContinuousOn (fun t => f.slope (g t)) (Icc (θ/2) (2*θ)) := by
    unfold Frame.slope
    exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun t ht => (sel t ht).npos.ne')
  have ord : θ/2 ≤ 2*θ := by linarith only [h.pt]
  have low : f.slope (g (θ/2)) ≤ f.slope (c.residual X) := by
    unfold g X
    linarith only [(sel (θ/2) ⟨le_rfl,ord⟩).ratio.2,h.ratio.1,h.pt]
  have high : f.slope (c.residual X) ≤ f.slope (g (2*θ)) := by
    unfold g X
    linarith only [(sel (2*θ) ⟨ord,le_rfl⟩).ratio.1,h.ratio.2,h.pt]
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc ord hc ⟨low,high⟩
  have he : inner ℝ c.u f.e ≠ 0 := by
    have d := norm_sub_sq_real c.u f.e
    rw [c.unit,f.norme] at d
    have e := h.small.near
    unfold η at e
    intro hz
    nlinarith only [e,d,hz,norm_nonneg (c.u-f.e)]
  have k := f.proportional he (c.residual_orth X)
    (c.residual_orth (R t • f.V t (W t))) h.npos (sel t ht).npos eq.symm
  refine ⟨t,ht,_,?_,k⟩
  apply (le_div_iff₀ h.npos).mpr
  linarith only [h.height.2,(sel t ht).height.1,large t ht,h.pr]

/-- Every point of the short station segment remains in the angular
window. The last inequality retains the scale of the offset bounds. -/
theorem enlarged_chart (h : Selected f c θ ρ t x) {Z : E}
    (near : ‖Z - ρ • f.V t x‖ ≤ ρ*t/50000) :
    ∃ r u v : ℝ, Z = r • f.V u v ∧ 0 < r ∧ u ∈ Icc (θ/4) (4*θ) ∧
      |v| ≤ σ₀*u ∧ ρ*t/2 ≤ r*u := by
  let H := inner ℝ Z f.N
  let D := inner ℝ Z f.T
  have close (w : E) (hw : ‖w‖ = 1) :
      |inner ℝ Z w - ρ*inner ℝ (f.V t x) w| ≤ ρ*t/50000 := by
    have a := abs_real_inner_le_norm (Z - ρ • f.V t x) w
    rw [inner_sub_left,real_inner_smul_left,hw,mul_one] at a
    exact a.trans near
  have hn := close f.N f.normN
  rw [f.VN,mul_one] at hn
  have ht := close f.T f.normT
  rw [f.VT] at ht
  have he := close f.e f.norme
  rw [f.Ve] at he
  rw [abs_le] at hn ht he
  have Hsmall : 9*ρ/10 ≤ H := by
    unfold H
    linarith only [hn.1,h.pr,mul_le_mul_of_nonneg_left h.upper h.pr.le]
  have Hlarge : H ≤ 11*ρ/10 := by
    unfold H
    linarith only [hn.2,h.pr,mul_le_mul_of_nonneg_left h.upper h.pr.le]
  have Hp : 0 < H := by linarith only [Hsmall,h.pr]
  have dsmall : 9*ρ*t/10 ≤ D := by
    unfold D
    linarith only [ht.1,mul_pos h.pr h.positive]
  have dlarge : D ≤ 11*ρ*t/10 := by
    unfold D
    linarith only [ht.2,mul_pos h.pr h.positive]
  refine ⟨H,D/H,inner ℝ Z f.e/H,f.coordinates rfl Hp,Hp,⟨?_,?_⟩,?_,?_⟩
  · rw [le_div_iff₀ Hp]
    linarith only [dsmall,mul_le_mul_of_nonneg_right Hlarge h.pt.le,
      mul_le_mul_of_nonneg_left h.time.1 h.pr.le,mul_pos h.pr h.pt]
  · rw [div_le_iff₀ Hp]
    linarith only [dlarge,mul_le_mul_of_nonneg_right Hsmall h.pt.le,
      mul_le_mul_of_nonneg_left h.time.2 h.pr.le,mul_pos h.pr h.pt]
  · rw [abs_div,abs_of_pos Hp,← mul_div_assoc,div_le_div_iff_of_pos_right Hp,abs_le]
    have w := abs_le.mp h.width
    unfold σ₀
    unfold η at w
    constructor <;> linarith only [dsmall,he.1,he.2,mul_le_mul_of_nonneg_left w.1 h.pr.le,
      mul_le_mul_of_nonneg_left w.2 h.pr.le,mul_pos h.pr h.positive]
  · rw [mul_div_cancel₀ _ Hp.ne']
    linarith only [dsmall,mul_pos h.pr h.positive]

theorem Higher.nearby (ord : Higher f i j θ) (h : Selected f c θ ρ t x)
    {Z : E} (near : ‖Z - ρ • f.V t x‖ ≤ ρ*t/50000)
    (pi : ‖i.p‖ ≤ ρ*t/2000) (pj : ‖j.p‖ ≤ ρ*t/2000)
    (tie : i.score Z = j.score Z) : 0 < inner ℝ (i.foot Z - j.foot Z) c.u := by
  obtain ⟨r,u,v,rfl,pr,hu,hv,scale⟩ := enlarged_chart h near
  have w : Window σ₀ u v :=
    ⟨by norm_num [σ₀], le_rfl, by linarith only [h.pt,hu.1], hu.2.trans h.size, hv⟩
  apply oriented (enlarge ord.si h.pt hu.1) (enlarge ord.sj h.pt hu.1) w pr _ _
    (ord.su u hu) (ord.sp u hu) (ord.all h.pt h.size hu hv) tie
  · exact h.small.near.trans (by norm_num [η])
  · unfold σ₀; linarith only [pi,scale]
  · unfold σ₀; linarith only [pj,scale]

theorem segment_bound (h : Selected f c θ r θ y) (g : Selected f c θ ρ t x)
    (large : 4*r ≤ ρ) {s : ℝ}
    (hs : s ∈ uIcc (c.station (r • f.V θ y)) (c.station (ρ • f.V t x))) :
    ‖c.parallel (c.residual (ρ • f.V t x)) s - ρ • f.V t x‖ ≤ ρ*t/50000 := by
  let X := r • f.V θ y
  let Y := ρ • f.V t x
  have size : r*θ ≤ ρ*t := by
    linarith only [mul_le_mul_of_nonneg_right large h.pt.le,
      mul_le_mul_of_nonneg_left g.time.1 g.pr.le,mul_pos h.pr h.pt]
  have atX : |c.station X| ≤ ρ*t/100000 := by
    unfold X
    linarith only [size,h.station]
  have atY : |c.station Y| ≤ ρ*t/100000 := g.station
  have hs' : |s| ≤ ρ*t/100000 := by
    rw [abs_le]
    exact uIcc_subset_Icc (abs_le.mp atX) (abs_le.mp atY) hs
  have eq : c.parallel (c.residual Y) s - Y = (s - c.station Y) • c.u := by
    unfold Site.parallel Site.residual Site.foot Site.atStation
    module
  rw [eq,norm_smul,Real.norm_eq_abs,c.unit,mul_one]
  linarith only [hs',atY,abs_sub s (c.station Y)]

/-- A continuous winning family for a middle label cannot stay at
heights at least four times the first height. -/
theorem middle_height (h : Selected f c θ r θ y)
    (ca : Higher f c a θ) (bc : Higher f b c θ)
    (pa : ‖a.p‖ ≤ η*r*θ) (pb : ‖b.p‖ ≤ η*r*θ)
    (la : c.score (r • f.V θ y) < a.score (r • f.V θ y))
    (lb : c.score (r • f.V θ y) < b.score (r • f.V θ y))
    (R W : ℝ → ℝ)
    (contR : ContinuousOn R (Icc (θ/2) (2*θ)))
    (contW : ContinuousOn W (Icc (θ/2) (2*θ)))
    (sel : ∀ t ∈ Icc (θ/2) (2*θ), Selected f c θ (R t) t (W t))
    (wins : ∀ t ∈ Icc (θ/2) (2*θ),
      let Y := R t • f.V t (W t)
      a.score Y ≤ c.score Y ∧ b.score Y ≤ c.score Y) :
    ∃ t ∈ Icc (θ/2) (2*θ), R t < 4*r := by
  by_contra! large
  obtain ⟨t,ht,k,hk,same⟩ := match_normal h R W contR contW sel large
  have g := sel t ht
  have wo := wins t ht
  have scale : η*r*θ ≤ R t*t/2000 := by
    unfold η
    linarith only [mul_le_mul_of_nonneg_right (large t ht) h.pt.le,
      mul_le_mul_of_nonneg_left ht.1 g.pr.le,mul_pos h.pr h.pt]
  apply hk.not_gt
  apply a.middle_shorter c b la lb wo.1 wo.2 same
  · intro s hs
    have hu := Icc_subset_uIcc hs
    rw [uIcc_comm] at hu
    exact ca.nearby g (segment_bound h g (large t ht) hu) (h.off.trans scale) (pa.trans scale)
  · intro s hs
    exact bc.nearby g (segment_bound h g (large t ht) (Icc_subset_uIcc hs))
      (pb.trans scale) (h.off.trans scale)

end Voronoi.Exponent.Angular
