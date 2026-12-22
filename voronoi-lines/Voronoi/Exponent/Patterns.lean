import Voronoi.Exponent.SideSigns

/-! # Transfers and triple comparisons for the comparable angular test -/

namespace Voronoi.Exponent.Angular

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : Frame E} {i j a b c d : Site E} {L U α δ ρ t x : ℝ}

noncomputable def slice (f : Frame E) (i : Site E) (ρ t x : ℝ) :=
  i.score (ρ • f.V t x)

theorem slice_deriv (i j : Site E) (f : Frame E) (ρ t x : ℝ) :
    HasDerivAt (fun v => slice f i ρ t v - slice f j ρ t v)
    (ρ * inner ℝ (i.foot (ρ • f.V t x) - j.foot (ρ • f.V t x)) f.e) x := by
  have d : HasDerivAt (fun v => ρ • f.V t v) (ρ • f.e) x := by
    simpa only [one_smul] using
      (((hasDerivAt_id' x).smul_const f.e).const_add (f.N + t • f.T)).const_smul ρ
  rw [← real_inner_smul_right]
  exact i.gap_deriv j d

namespace Pair

variable (h : Pair f i j L U δ α t)
include h

theorem side (hx : |x| ≤ 100*α*t) : |x| ≤ σ₀*t :=
  hx.trans (mul_le_mul_of_nonneg_right h.toScales.wide h.pt.le)

/-- The contact chord is controlled at every tie inside the strip. -/
theorem inside_cone (hr : L ≤ ρ) (hx : |x| ≤ 100*α*t)
    (tie : i.score (ρ • f.V t x) = j.score (ρ • f.V t x)) :
    ∃ r : ℝ, 0 < r ∧
    ‖(i.foot (ρ • f.V t x) - j.foot (ρ • f.V t x)) - r • f.e‖ ≤ r/4 := by
  have pr := h.low.trans_le hr
  have ds : δ ≤ σ₀ := (h.le.trans h.thin).trans (by norm_num [η,σ₀])
  have sc {k : Site E} (g : Small f k δ t) : Small f k σ₀ t :=
    ⟨g.near.trans ds,g.tilt.trans (mul_le_mul_of_nonneg_right ds h.pt.le)⟩
  have d := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ds pr.le) h.pt.le
  obtain ⟨pi,pj⟩ := h.at_height hr
  exact cone (sc h.si) (sc h.sj) ⟨by norm_num [σ₀], le_rfl,h.pt,h.ht,h.side hx⟩ pr
    (pi.trans d) (pj.trans d) h.su h.sp
    ((half_pos h.leadpos).trans_le (h.factor (h.side hx)).1) tie

theorem up (hr : L ≤ ρ) :
    Crossing.Up (fun v => slice f i ρ t v - slice f j ρ t v) (-(100*α*t)) (100*α*t) := by
  refine ⟨(continuous_iff_continuousAt.mpr fun v =>
    (slice_deriv i j f ρ t v).continuousAt).continuousOn,?_⟩
  intro v hv zero
  obtain ⟨r,pr,hc⟩ := h.inside_cone hr (abs_le.mpr hv) (sub_eq_zero.mp zero)
  have he : ‖f.e - (1:ℝ) • f.e‖ ≤ 1/4 := by simp
  exact ⟨_,mul_pos (h.low.trans_le hr)
    (acute_cones f.norme pr zero_lt_one hc he),slice_deriv i j f ρ t v⟩

theorem width (hx : |x| ≤ δ*t) : |x| < 100*α*t :=
  hx.trans_lt (mul_lt_mul_of_pos_right (by linarith only [h.le,h.toScales.ap]) h.pt)

theorem feet (hr : L ≤ ρ) (hx : |x| ≤ 100*α*t) :
    ‖i.foot (ρ • f.V t x)‖ ≤ 400*α*ρ*t ∧ ‖j.foot (ρ • f.V t x)‖ ≤ 400*α*ρ*t := by
  have pr := h.low.trans_le hr
  have ds : δ ≤ 100*α := by linarith only [h.le,h.toScales.ap]
  have sc {k : Site E} (g : Small f k δ t) : Small f k (100*α) t :=
    ⟨g.near.trans ds,g.tilt.trans (mul_le_mul_of_nonneg_right ds h.pt.le)⟩
  have d := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ds pr.le) h.pt.le
  obtain ⟨pi,pj⟩ := h.at_height hr
  constructor
  · linarith only [(sc h.si).foot h.pt.le hx pr.le (pi.trans d)]
  · linarith only [(sc h.sj).foot h.pt.le hx pr.le (pj.trans d)]

end Pair

/-- Two strict pair witnesses at the given t. Only the height r of
the first one needs to be selected continuously in the final test. -/
structure Alternating (f : Frame E) (a b c d : Site E) (L U δ α t r : ℝ) : Prop where
  ba : Pair f b a L U δ α t
  ca : Pair f c a L U δ α t
  bc : Pair f b c L U δ α t
  db : Pair f d b L U δ α t
  dc : Pair f d c L U δ α t
  height : r ∈ Ioo L U
  left : ∃ u : ℝ, |u| ≤ δ*t ∧
    slice f b r t u = slice f a r t u ∧ slice f c r t u < slice f b r t u ∧
    slice f d r t u < slice f b r t u
  right : ∃ s ∈ Ioo L U, ∃ v : ℝ, |v| ≤ δ*t ∧
    slice f d s t v = slice f c s t v ∧ slice f b s t v < slice f c s t v ∧
    slice f a s t v < slice f c s t v

namespace Alternating

variable {r : ℝ} (h : Alternating f a b c d L U δ α t r)
include h

theorem boundary (hr : L ≤ ρ) :
    gap f b c ρ t (-(100*α*t)) < 0 ∧ 0 < gap f b c ρ t (100*α*t) := by
  obtain ⟨u,hu,_,pu,_⟩ := h.left
  obtain ⟨s,hs,v,hv,_,nv,_⟩ := h.right
  apply h.bc.boundaries _ hr
  exact h.bc.squeeze (Ioo_subset_Icc_self h.height) hu (Ioo_subset_Icc_self hs) hv
    (div_pos (sub_pos.mpr pu) (h.bc.low.trans h.height.1))
    (div_neg_of_neg_of_pos (sub_neg.mpr nv) (h.bc.low.trans hs.1))

theorem acute_low (hr : L ≤ ρ) (hx : |x| ≤ 100*α*t)
    (tie : b.score (ρ • f.V t x) = c.score (ρ • f.V t x))
    (ab : a.score (ρ • f.V t x) = b.score (ρ • f.V t x)) :
    let X := ρ • f.V t x
    0 < inner ℝ (a.foot X - b.foot X) (a.foot X - c.foot X) := by
  obtain ⟨p,hp,ep⟩ := h.ba.inside_cone hr hx ab.symm
  obtain ⟨q,hq,eq⟩ := h.ca.inside_cone hr hx (ab.trans tie).symm
  have dot := acute_cones f.norme hp hq ep eq
  dsimp only
  rw [← neg_sub (b.foot _) (a.foot _),← neg_sub (c.foot _) (a.foot _),
    inner_neg_left,inner_neg_right,neg_neg]
  exact dot

theorem acute_high (hr : L ≤ ρ) (hx : |x| ≤ 100*α*t)
    (tie : b.score (ρ • f.V t x) = c.score (ρ • f.V t x))
    (db : d.score (ρ • f.V t x) = b.score (ρ • f.V t x)) :
    let X := ρ • f.V t x
    0 < inner ℝ (d.foot X - b.foot X) (d.foot X - c.foot X) := by
  obtain ⟨p,hp,ep⟩ := h.db.inside_cone hr hx db
  obtain ⟨q,hq,eq⟩ := h.dc.inside_cone hr hx (db.trans tie)
  exact acute_cones f.norme hp hq ep eq

end Alternating

/-- Input to the passage argument at one slope. The actual half-width
is 100βt. Only transverse projections of the velocity are needed, so
β can be arbitrarily large relative to the speed parameter α. -/
structure Corridor (f : Frame E) (a b c d : Site E) (L U δ α β t r : ℝ) : Prop where
  bc : Pair f b c L U δ α t
  height : r ∈ Ioo L U
  left : ∃ u : ℝ, |u| < 100*β*t ∧
    slice f b r t u = slice f a r t u ∧ slice f c r t u < slice f b r t u ∧
    slice f d r t u < slice f b r t u
  right : ∃ s ∈ Ioo L U, ∃ v : ℝ, |v| < 100*β*t ∧
    slice f d s t v = slice f c s t v ∧ slice f b s t v < slice f c s t v ∧
    slice f a s t v < slice f c s t v
  boundary : ∀ {ρ}, L ≤ ρ →
    gap f b c ρ t (-(100*β*t)) < 0 ∧ 0 < gap f b c ρ t (100*β*t)
  up_ba : ∀ {ρ}, L ≤ ρ →
    Crossing.Up (fun v => slice f b ρ t v - slice f a ρ t v) (-(100*β*t)) (100*β*t)
  up_ca : ∀ {ρ}, L ≤ ρ →
    Crossing.Up (fun v => slice f c ρ t v - slice f a ρ t v) (-(100*β*t)) (100*β*t)
  up_bc : ∀ {ρ}, L ≤ ρ →
    Crossing.Up (fun v => slice f b ρ t v - slice f c ρ t v) (-(100*β*t)) (100*β*t)
  up_db : ∀ {ρ}, L ≤ ρ →
    Crossing.Up (fun v => slice f d ρ t v - slice f b ρ t v) (-(100*β*t)) (100*β*t)
  up_dc : ∀ {ρ}, L ≤ ρ →
    Crossing.Up (fun v => slice f d ρ t v - slice f c ρ t v) (-(100*β*t)) (100*β*t)
  acute_low : ∀ {ρ x}, L ≤ ρ → |x| ≤ 100*β*t →
    b.score (ρ • f.V t x) = c.score (ρ • f.V t x) →
    a.score (ρ • f.V t x) = b.score (ρ • f.V t x) →
    let X := ρ • f.V t x
    0 < inner ℝ (a.foot X - b.foot X) (a.foot X - c.foot X)
  acute_high : ∀ {ρ x}, L ≤ ρ → |x| ≤ 100*β*t →
    b.score (ρ • f.V t x) = c.score (ρ • f.V t x) →
    d.score (ρ • f.V t x) = b.score (ρ • f.V t x) →
    let X := ρ • f.V t x
    0 < inner ℝ (d.foot X - b.foot X) (d.foot X - c.foot X)
  projection : ∀ {ρ x}, L ≤ ρ → |x| ≤ 100*β*t → ∀ {e : E}, ‖e‖ = 1 → inner ℝ f.e e = 0 →
    |inner ℝ (Flow.field b c (ρ • f.V t x)) e - 2*inner ℝ (ρ • f.V t x) e| ≤ 800*α*ρ*t

namespace Corridor

variable {β r : ℝ} (h : Corridor f a b c d L U δ α β t r)
include h

theorem interior (hr : L ≤ ρ) (hx : |x| ≤ 100*β*t)
    (tie : slice f b ρ t x = slice f c ρ t x) : |x| < 100*β*t := by
  have z : gap f b c ρ t x = 0 := by
    change (slice f b ρ t x - slice f c ρ t x) / ρ = 0
    rw [tie,sub_self,zero_div]
  obtain ⟨l,u⟩ := abs_le.mp hx
  rw [abs_lt]
  constructor
  · exact l.lt_of_ne (by rintro eq; rw [← eq] at z; exact (h.boundary hr).1.ne z)
  · exact u.lt_of_ne (by rintro eq; rw [eq] at z; exact (h.boundary hr).2.ne' z)

/-- At the height of the first witness, *every* middle tie in the
strip has the first strict comparison pattern. -/
theorem first (hx : |x| ≤ 100*β*t)
    (tie : slice f b r t x = slice f c r t x) :
    slice f b r t x < slice f a r t x ∧ slice f d r t x < slice f b r t x := by
  obtain ⟨u,hu,atU,pu,du⟩ := h.left
  have hr := h.height.1.le
  obtain ⟨lx,ux⟩ := abs_le.mp hx
  obtain ⟨lu,uu⟩ := abs_le.mp hu.le
  have xu : x < u := by
    by_contra! hle
    have e := ((h.up_bc hr).restrict lu ux).positive hle (sub_pos.mpr pu)
    exact e.ne (sub_eq_zero.mpr tie).symm
  obtain ⟨hi,_,lo⟩ := Crossing.left_pattern (A:=slice f a r t) (B:=slice f b r t)
    (C:=slice f c r t) (D:=slice f d r t) xu ((h.up_ba hr).restrict lx uu)
    ((h.up_db hr).restrict lx uu) atU du tie
  exact ⟨hi,lo.trans_eq tie.symm⟩

/-- At the height of the second witness there is a middle tie with
the opposite pattern, strictly inside the strip. -/
theorem second :
    ∃ s ∈ Ioo L U, ∃ v : ℝ, |v| < 100*β*t ∧
      slice f b s t v = slice f c s t v ∧
      slice f a s t v < slice f b s t v ∧ slice f b s t v < slice f d s t v := by
  obtain ⟨s,hs,v,hv,atV,nv,av⟩ := h.right
  have hr := hs.1.le
  have pr := h.bc.low.trans hs.1
  obtain ⟨lv,uv⟩ := abs_lt.mp hv
  have plus : 0 < slice f b s t (100*β*t)-slice f c s t (100*β*t) :=
    (div_pos_iff_of_pos_right pr).mp (h.boundary hr).2
  have up := (h.up_bc hr).restrict lv.le le_rfl
  obtain ⟨u,hu,hz⟩ := intermediate_value_Icc uv.le up.cont
    ⟨(sub_neg.mpr nv).le,plus.le⟩
  have tie := sub_eq_zero.mp hz
  have vu : v < u := hu.1.lt_of_ne (by rintro eq; rw [← eq] at tie; exact nv.ne tie)
  have hx : |u| ≤ 100*β*t := abs_le.mpr ⟨lv.le.trans hu.1,hu.2⟩
  obtain ⟨lo,_,hi⟩ := Crossing.right_pattern (A:=slice f a s t) (B:=slice f b s t)
    (C:=slice f c s t) (D:=slice f d s t) vu ((h.up_ca hr).restrict lv.le hu.2)
    ((h.up_dc hr).restrict lv.le hu.2) atV av tie
  exact ⟨s,hs,u,h.interior hr hx tie,tie,lo,tie.trans_lt hi⟩

end Corridor

end Voronoi.Exponent.Angular
