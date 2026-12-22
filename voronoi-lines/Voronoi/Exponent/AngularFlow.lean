import Voronoi.Exponent.Patterns
import Voronoi.Exponent.Passage

/-!
# Comparable-height angular exclusion by the residual-sum flow

This file verifies the passage estimates in the actual angular
chart, including the barriers for its third coordinate.
-/

namespace Voronoi.Exponent.Angular

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : Frame E} {a b c d : Site E} {L U α δ ρ t x θ : ℝ} {p : ℝ → E}

noncomputable def H (f : Frame E) (p : ℝ → E) (s : ℝ) := inner ℝ (p s) f.N
noncomputable def T (f : Frame E) (p : ℝ → E) (s : ℝ) := inner ℝ (p s) f.T
noncomputable def B (f : Frame E) (p : ℝ → E) (s : ℝ) := inner ℝ (p s) f.e

noncomputable def time (f : Frame E) (p : ℝ → E) (s : ℝ) := T f p s / H f p s
noncomputable def width (f : Frame E) (p : ℝ → E) (s : ℝ) := B f p s / H f p s

def domain (f : Frame E) (p : ℝ → E) (L U θ α : ℝ) : Set ℝ :=
  {s | H f p s ∈ Ioo L U ∧ |T f p s - θ*H f p s| < H f p s*(θ/2) ∧
       |B f p s| < 100*α*T f p s}

theorem domain_open (f : Frame E) (L U θ α : ℝ) (cont : Continuous p) :
    IsOpen (domain f p L U θ α) := by
  have hh : Continuous (H f p) := by unfold H; fun_prop
  have ht : Continuous (T f p) := by unfold T; fun_prop
  have hb : Continuous (B f p) := by unfold B; fun_prop
  exact (isOpen_Ioo.preimage hh).inter ((isOpen_lt
    (ht.sub (continuous_const.mul hh) |>.abs) (hh.mul continuous_const)).inter
    (isOpen_lt hb.abs (continuous_const.mul ht)))

theorem domain_iff {s : ℝ} (low : 0 < L) :
    s ∈ domain f p L U θ α ↔ H f p s ∈ Ioo L U ∧
      |time f p s - θ| < θ/2 ∧ |width f p s| < 100*α*time f p s := by
  unfold domain
  rw [mem_setOf_eq]
  refine and_congr_right fun h => ?_
  have ph := low.trans h.1
  unfold time width
  rw [div_sub' ph.ne',mul_comm (H f p s) θ,abs_div,abs_div,abs_of_pos ph,
    div_lt_iff₀ ph,mul_comm (θ/2),← mul_div_assoc (100*α),div_lt_div_iff_of_pos_right ph]

theorem domain_closure (cont : Continuous p) {s : ℝ} (hs : s ∈ closure (domain f p L U θ α))
    (low : 0 < L) : H f p s ∈ Icc L U ∧
      |time f p s - θ| ≤ θ/2 ∧ |width f p s| ≤ 100*α*time f p s := by
  have hh : Continuous (H f p) := by unfold H; fun_prop
  have ht : Continuous (T f p) := by unfold T; fun_prop
  have hb : Continuous (B f p) := by unfold B; fun_prop
  let V := {s | H f p s ∈ Icc L U ∧ |T f p s - θ*H f p s| ≤ H f p s*(θ/2) ∧
       |B f p s| ≤ 100*α*T f p s}
  have closed : IsClosed V := (isClosed_Icc.preimage hh).inter ((isClosed_le
    (ht.sub (continuous_const.mul hh) |>.abs) (hh.mul continuous_const)).inter
    (isClosed_le hb.abs (continuous_const.mul ht)))
  have sub : domain f p L U θ α ⊆ V := fun _ h =>
    ⟨Ioo_subset_Icc_self h.1,h.2.1.le,h.2.2.le⟩
  have hv := closure_minimal sub closed hs
  have ph := low.trans_le hv.1.1
  unfold time width
  rw [div_sub' ph.ne',mul_comm (H f p s) θ,abs_div,abs_div,abs_of_pos ph,
    div_le_iff₀ ph,mul_comm (θ/2),← mul_div_assoc (100*α),div_le_div_iff_of_pos_right ph]
  exact hv

theorem point {s : ℝ} (hs : 0 < H f p s) :
    p s = H f p s • f.V (time f p s) (width f p s) :=
  f.coordinates rfl hs

theorem proj_deriv (flow : Flow.Solves b c p) (e : E) (s : ℝ) :
    HasDerivAt (fun z => inner ℝ (p z) e) (inner ℝ (Flow.field b c (p s)) e) s := by
  simpa only [inner_zero_right,add_zero,zero_add] using
    HasDerivAt.inner ℝ (flow s) (hasDerivAt_const s e)

theorem speed_eq (flow : Flow.Solves b c p) {s : ℝ} (hs : 0 < H f p s) :
    HasDerivAt (time f p)
    ((inner ℝ (Flow.field b c (p s)) f.T -
      time f p s * inner ℝ (Flow.field b c (p s)) f.N) / H f p s) s := by
  convert (proj_deriv flow f.T s).div (proj_deriv flow f.N s) hs.ne' using 1
  unfold time T H
  unfold H at hs
  field_simp

theorem proj_close (h : Pair f b c L U δ α t) (hr : L ≤ ρ) (hx : |x| ≤ 100*α*t)
    {e : E} (unit : ‖e‖ = 1) :
    |inner ℝ (Flow.field b c (ρ • f.V t x)) e - 2*inner ℝ (ρ • f.V t x) e| ≤
      800*α*ρ*t := by
  obtain ⟨hb,hc⟩ := h.feet hr hx
  have a := abs_real_inner_le_norm (b.foot (ρ • f.V t x)) e
  have z := abs_real_inner_le_norm (c.foot (ρ • f.V t x)) e
  rw [unit,mul_one] at a z
  rw [abs_le] at a z
  rw [Flow.field,Site.residual,Site.residual,inner_add_left,inner_sub_left,inner_sub_left,abs_le]
  constructor <;> linarith only [a.1,a.2,z.1,z.2,hb,hc]

theorem Alternating.corridor {r : ℝ} (h : Alternating f a b c d L U δ α t r) :
    Corridor f a b c d L U δ α α t r := by
  refine ⟨h.bc,h.height,?_,?_,h.boundary,h.ba.up,h.ca.up,h.bc.up,h.db.up,h.dc.up,
    h.acute_low,h.acute_high,fun {_ _} hr hx {_} unit _ => proj_close h.bc hr hx unit⟩
  · obtain ⟨u,hu,rest⟩ := h.left
    exact ⟨u,h.bc.width hu,rest⟩
  · obtain ⟨s,hs,v,hv,rest⟩ := h.right
    exact ⟨s,hs,v,h.bc.width hv,rest⟩

variable {β : ℝ}
theorem velocity {r : ℝ} (flow : Flow.Solves b c p) {s : ℝ}
    (g : Corridor f a b c d L U δ α β (time f p s) r) (hr : L ≤ H f p s)
    (ht : time f p s ≤ 2*θ) (hx : |width f p s| ≤ 100*β*time f p s) :
    DifferentiableAt ℝ (time f p) s ∧ DifferentiableAt ℝ (H f p) s ∧
    |deriv (time f p) s| ≤ 3200*α*θ ∧ L ≤ deriv (H f p) s := by
  let h := g.bc
  have pr := h.low.trans_le hr
  have hp := g.projection hr hx f.normN f.eN
  have tp := g.projection hr hx f.normT f.eT
  rw [← point pr] at hp tp
  change |inner ℝ (Flow.field b c (p s)) f.N - 2*H f p s| ≤ _ at hp
  change |inner ℝ (Flow.field b c (p s)) f.T - 2*T f p s| ≤ _ at tp
  have dt := speed_eq flow pr
  have dh : HasDerivAt (H f p) (inner ℝ (Flow.field b c (p s)) f.N) s :=
    proj_deriv flow f.N s
  refine ⟨dt.differentiableAt,dh.differentiableAt,?_,?_⟩
  · have nt : time f p s * H f p s = T f p s := div_mul_cancel₀ _ pr.ne'
    have hpt := mul_le_mul_of_nonneg_left hp h.pt.le
    have ub := mul_le_mul_of_nonneg_right h.ht
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 800) h.toScales.ap.le)
        pr.le) h.pt.le)
    have ub' := mul_le_mul_of_nonneg_left ht (mul_nonneg h.toScales.ap.le pr.le)
    rw [← abs_of_pos h.pt,← abs_mul,abs_le] at hpt
    rw [abs_of_pos h.pt] at hpt
    rw [abs_le] at tp
    rw [dt.deriv,abs_div,abs_of_pos pr,div_le_iff₀ pr,abs_le]
    constructor <;> linarith only [hpt.1,hpt.2,tp.1,tp.2,nt,ub,ub']
  · rw [dh.deriv]
    have small := h.thin
    unfold η at small
    linarith only [(abs_le.mp hp).1,pr,hr,mul_le_mul_of_nonneg_right small pr.le,
      mul_le_mul_of_nonneg_left h.ht (mul_nonneg h.toScales.ap.le pr.le)]

variable {R : ℝ → ℝ}

/-- The domain of the integral curve really is a strip in the sense
of the scalar passage lemma. Middle ties prevent a width exit. -/
theorem strip (flow : Flow.Solves b c p) (tie : b.score (p 0) = c.score (p 0))
    (start : 0 ∈ domain f p L U θ β) (init : time f p 0 = θ)
    (test : ∀ t ∈ Icc (θ/2) (2*θ), Corridor f a b c d L U δ α β t (R t))
    (pt : 0 < θ) :
    Passage.Strip (domain f p L U θ β) (time f p) (H f p) (θ/2) L U (3200*α*θ) L := by
  have g := (test θ ⟨by linarith, by linarith⟩).bc.toScales
  have cp : Continuous p := continuous_iff_continuousAt.mpr fun s => (flow s).continuousAt
  have r {s : ℝ} (hs : s ∈ closure (domain f p L U θ β)) :=
    domain_closure cp hs g.low
  have rat {s : ℝ} (hs : s ∈ closure (domain f p L U θ β)) :
      time f p s ∈ Icc (θ/2) (2*θ) := by
    obtain ⟨l,u⟩ := abs_le.mp (r hs).2.1
    exact ⟨by linarith,by linarith⟩
  refine ⟨domain_open f L U θ β cp,start,start.1,?_,?_,?_,?_,?_,g.low,?_⟩
  · intro s hs
    rw [init]
    exact ⟨(r hs).2.1,(r hs).1⟩
  · intro s hs center hi
    rw [init] at center
    rw [domain_iff g.low]
    refine ⟨hi,center,(test _ (rat hs)).interior hi.1.le (r hs).2.2 ?_⟩
    unfold slice
    rw [← point (g.low.trans hi.1)]
    exact Flow.stays flow tie s
  · unfold time
    exact ContinuousOn.div (by unfold T; fun_prop) (by unfold H; fun_prop)
      fun s hs => (g.low.trans_le (r hs).1.1).ne'
  · unfold H
    fun_prop
  · intro s hs
    have hc := subset_closure hs
    exact velocity flow (test _ (rat hc)) (r hc).1.1 (rat hc).2 (r hc).2.2
  · linarith only [mul_le_mul_of_nonneg_right g.budget pt.le,mul_pos pt g.low,
      mul_pos (mul_pos g.ap pt) g.low]

theorem nonparallel (h : Pair f b c L U δ α t) :
    -1 < inner ℝ b.u c.u ∧ inner ℝ b.u c.u < 1 := by
  have sep : b.u ≠ c.u := by
    intro e
    have d := h.order
    rw [e,sub_self,inner_zero_left] at d
    exact lt_irrefl _ d
  have lower := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr sep))
  have small : ‖b.u-c.u‖ ≤ 1 := by
    have he := dist_triangle b.u f.e c.u
    simp only [dist_eq_norm] at he
    rw [norm_sub_rev f.e c.u] at he
    have d := h.le.trans h.thin
    unfold η at d
    linarith only [he,h.si.near,h.sj.near,d]
  have upper := pow_le_pow_left₀ (norm_nonneg _) small 2
  rw [norm_sub_sq_real,b.unit,c.unit] at lower upper
  constructor <;> linarith only [lower,upper]

/-- At comparable heights, alternating angular edges are impossible.
Continuity is needed only for the first height function. -/
theorem Corridor.impossible (pt : 0 < θ)
    (test : ∀ t ∈ Icc (θ/2) (2*θ), Corridor f a b c d L U δ α β t (R t))
    (continuous : ContinuousOn R (Icc (θ/2) (2*θ))) : False := by
  have h := test θ ⟨by linarith, by linarith⟩
  obtain ⟨r,hr,v,hv,eq,lo,hi⟩ := h.second
  have pr := h.bc.low.trans hr.1
  obtain ⟨l,u⟩ := nonparallel h.bc
  obtain ⟨p,hp,flow⟩ := Flow.exists_flow b c (r • f.V θ v) l u
  have ht : time f p 0 = θ := by
    simp [time,T,H,hp,real_inner_smul_left,mul_div_cancel_left₀ _ pr.ne']
  have hh : H f p 0 = r := by simp [H,hp,real_inner_smul_left]
  have hw : width f p 0 = v := by
    simp [width,B,hh,hp,real_inner_smul_left,mul_div_cancel_left₀ _ pr.ne']
  have start : 0 ∈ domain f p L U θ β := by
    rw [domain_iff h.bc.low,ht,hh,hw,sub_self,abs_zero]
    exact ⟨hr,half_pos pt,hv⟩
  have tie : b.score (p 0) = c.score (p 0) := by rw [hp]; exact eq
  have st := strip flow tie start ht test pt
  have cp : Continuous p := continuous_iff_continuousAt.mpr fun s => (flow s).continuousAt
  have rng {s : ℝ} (hs : s ∈ closure (domain f p L U θ β)) :=
    domain_closure cp hs h.bc.low
  have tmem {s : ℝ} (hs : s ∈ closure (domain f p L U θ β)) :
      time f p s ∈ Icc (θ/2) (2*θ) := by
    obtain ⟨low,high⟩ := abs_le.mp (rng hs).2.1
    exact ⟨by linarith,by linarith⟩
  have sub : Icc (time f p 0-θ/2) (time f p 0+θ/2) ⊆ Icc (θ/2) (2*θ) := by
    rw [ht]
    exact Icc_subset_Icc (by linarith) (by linarith)
  apply Passage.crossing_impossible a d flow tie _ _ st R (continuous.mono sub)
    (fun s hs => (test _ (sub hs)).height)
  · rw [hp]
    exact ⟨lo,hi⟩
  · intro s hs hR
    have ph := h.bc.low.trans_le (rng hs).1.1
    have k := Flow.stays flow tie s
    have e : p s = R (time f p s) • f.V (time f p s) (width f p s) := by
      have e := point ph
      rw [hR] at e
      exact e
    rw [e] at k ⊢
    exact (test _ (tmem hs)).first (rng hs).2.2 k
  · intro s hs bc ab
    rw [point (h.bc.low.trans_le (rng hs).1.1)] at bc ab ⊢
    exact (test _ (tmem hs)).acute_low (rng hs).1.1 (rng hs).2.2 bc ab
  · intro s hs bc db
    rw [point (h.bc.low.trans_le (rng hs).1.1)] at bc db ⊢
    exact (test _ (tmem hs)).acute_high (rng hs).1.1 (rng hs).2.2 bc db

/-- At comparable heights, alternating angular edges are impossible.
Continuity is needed only for the first height function. -/
theorem no_alternation (pt : 0 < θ)
    (test : ∀ t ∈ Icc (θ/2) (2*θ), Alternating f a b c d L U δ α t (R t))
    (continuous : ContinuousOn R (Icc (θ/2) (2*θ))) : False :=
  Corridor.impossible pt (fun t ht => (test t ht).corridor) continuous

end Voronoi.Exponent.Angular
