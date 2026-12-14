import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# Chords on one lifted level

The interpolation in §3.1 of EXPONENT.md uses the lifted squared norm.
The path parameter is real and the input functions may be extended
constantly outside the unit interval.
-/

namespace Voronoi.Exponent.LiftedSlice

open Set

section RealPath

/-- An interval on which the foot at the left endpoint has crossed,
while the other foot has yet to reach the given height. -/
structure Crossing (f g : ℝ → ℝ) (s t : ℝ) : Prop where
  left : 0 ≤ s
  lt : s < t
  right : t ≤ 1
  first : f s = 0
  last : g t = 0
  above : ∀ x ∈ Ioc s t, 0 < f x
  below : ∀ x ∈ Ico s t, g x < 0

/-- If one foot is strictly above at the first simultaneous nonnegative
time, take the last preceding equality of that foot. -/
theorem crossing_of_first {f g : ℝ → ℝ} (hf : Continuous f) (hf₀ : f 0 < 0)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (pos : 0 < f t) (zero : g t = 0)
    (first : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ min (f x) (g x) → t ≤ x) :
    ∃ s, Crossing f g s t := by
  let Z := Icc 0 t ∩ {x | f x = 0}
  have compact : IsCompact Z :=
    isCompact_Icc.inter_right (isClosed_eq hf continuous_const)
  obtain ⟨z,hz,hfz⟩ := intermediate_value_Icc ht.1 hf.continuousOn ⟨hf₀.le,pos.le⟩
  obtain ⟨s,hs⟩ := compact.exists_isGreatest ⟨z,hz,hfz⟩
  have smem : s ∈ Icc 0 t := hs.1.1
  have eq : f s = 0 := hs.1.2
  have st : s < t := smem.2.lt_of_ne (by rintro rfl; exact pos.ne eq.symm)
  have above : ∀ x ∈ Ioc s t, 0 < f x := by
    intro x hx
    by_contra! h
    obtain ⟨y,hy,hfy⟩ := intermediate_value_Icc hx.2 hf.continuousOn ⟨h,pos.le⟩
    exact (hx.1.trans_le hy.1).not_ge (hs.2 ⟨⟨smem.1.trans (hx.1.le.trans hy.1),hy.2⟩,hfy⟩)
  refine ⟨s,smem.1,st,ht.2,eq,zero,above,?_⟩
  intro x hx
  by_contra! h
  have fn : 0 ≤ f x := by
    rcases hx.1.eq_or_lt with rfl | lt
    · exact eq.ge
    · exact (above x ⟨lt,hx.2.le⟩).le
  exact hx.2.not_ge (first x ⟨smem.1.trans hx.1,hx.2.le.trans ht.2⟩ (le_min fn h))

/-- The two moving heights may cross zero many times, or together.
A sufficient interval in one order always exists unless they share a zero. -/
theorem two_heights {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf₀ : f 0 < 0) (hg₀ : g 0 < 0) (hf₁ : 0 < f 1) (hg₁ : 0 < g 1) :
    (∃ t ∈ Icc (0:ℝ) 1, f t = 0 ∧ g t = 0) ∨
    (∃ s t, Crossing f g s t) ∨ (∃ s t, Crossing g f s t) := by
  let Z := Icc (0:ℝ) 1 ∩ {x | 0 ≤ min (f x) (g x)}
  have compact : IsCompact Z :=
    isCompact_Icc.inter_right (isClosed_le continuous_const (hf.min hg))
  have one : (1:ℝ) ∈ Z := ⟨⟨zero_le_one,le_rfl⟩,le_min hf₁.le hg₁.le⟩
  obtain ⟨t,ht⟩ := compact.exists_isLeast ⟨1,one⟩
  have tm : t ∈ Icc (0:ℝ) 1 := ht.1.1
  have tn : 0 ≤ min (f t) (g t) := ht.1.2
  have first : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ min (f x) (g x) → t ≤ x :=
    fun _ hx h => ht.2 ⟨hx,h⟩
  have minzero : min (f t) (g t) = 0 := by
    have low : min (f 0) (g 0) ≤ 0 := (min_le_left _ _).trans hf₀.le
    obtain ⟨u,hu,heq⟩ := intermediate_value_Icc tm.1 (hf.min hg).continuousOn
      (show 0 ∈ Icc _ _ from ⟨low,tn⟩)
    have ut : u = t := le_antisymm hu.2 (first u ⟨hu.1,hu.2.trans tm.2⟩ heq.ge)
    subst u
    exact heq
  have fn := tn.trans (min_le_left (f t) (g t))
  have gn := tn.trans (min_le_right (f t) (g t))
  rcases fn.eq_or_lt with hft | fp
  · rcases gn.eq_or_lt with hgt | gp
    · exact Or.inl ⟨t,tm,hft.symm,hgt.symm⟩
    have swap : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ min (g x) (f x) → t ≤ x := by
      intro x hx h
      rw [min_comm] at h
      exact first x hx h
    obtain ⟨s,hs⟩ := crossing_of_first hg hg₀ tm gp hft.symm swap
    exact Or.inr (Or.inr ⟨s,t,hs⟩)
  · have eq : g t = 0 := le_antisymm (by
      by_contra! h
      exact (lt_min fp h).ne minzero.symm) gn
    obtain ⟨s,hs⟩ := crossing_of_first hf hf₀ tm fp eq first
    exact Or.inr (Or.inl ⟨s,t,hs⟩)

/-- A time and a weight tracing the required level all the way from
one endpoint of a segment to the other, in either order. -/
structure Interpolation (f g : ℝ → ℝ) (τ u : ℝ → ℝ) : Prop where
  time : ContinuousOn τ (Icc 0 1)
  weight : ContinuousOn u (Icc 0 1)
  range : ∀ x ∈ Icc (0:ℝ) 1, τ x ∈ Icc (0:ℝ) 1 ∧ u x ∈ Icc (0:ℝ) 1
  ends : (u 0 = 0 ∧ u 1 = 1) ∨ (u 0 = 1 ∧ u 1 = 0)
  inside : ∀ x ∈ Ioo (0:ℝ) 1, u x ∈ Ioo (0:ℝ) 1
  level : ∀ x ∈ Icc (0:ℝ) 1, (1-u x)*f (τ x)+u x*g (τ x) = 0

theorem interpolate_crossing {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {s t : ℝ} (h : Crossing f g s t) : ∃ τ u, Interpolation f g τ u := by
  let τ (x : ℝ) := s + (t-s)*x
  let u (x : ℝ) := f (τ x)/(f (τ x)-g (τ x))
  have time : Continuous τ := by unfold τ; fun_prop
  have bounds : ∀ x ∈ Icc (0:ℝ) 1, τ x ∈ Icc s t := by
    intro x hx
    unfold τ
    exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h.lt.le) hx.1),
      by nlinarith [h.lt, hx.2]⟩
  have strict : ∀ x ∈ Ioo (0:ℝ) 1, τ x ∈ Ioo s t := by
    intro x hx
    unfold τ
    exact ⟨lt_add_of_pos_right _ (mul_pos (sub_pos.mpr h.lt) hx.1),
      by nlinarith [h.lt, hx.2]⟩
  have signs : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f (τ x) ∧ g (τ x) ≤ 0 ∧ 0 < f (τ x)-g (τ x) := by
    intro x hx
    have b := bounds x hx
    rcases b.1.eq_or_lt with e | e
    · rw [← e,h.first]
      have gneg := h.below s ⟨le_rfl,h.lt⟩
      exact ⟨le_rfl,gneg.le,sub_pos.mpr gneg⟩
    have pos := h.above _ ⟨e,b.2⟩
    have gneg : g (τ x) ≤ 0 := by
      rcases b.2.eq_or_lt with e' | e'
      · rw [e',h.last]
      · exact (h.below _ ⟨b.1,e'⟩).le
    exact ⟨pos.le,gneg,sub_pos.mpr (gneg.trans_lt pos)⟩
  refine ⟨τ,u,time.continuousOn,?_,?_,?_,?_,?_⟩
  · exact (hf.comp time).continuousOn.div
      ((hf.comp time).sub (hg.comp time)).continuousOn (fun x hx => (signs x hx).2.2.ne')
  · intro x hx
    obtain ⟨a,b,c⟩ := signs x hx
    have hτ := bounds x hx
    exact ⟨⟨h.left.trans hτ.1,hτ.2.trans h.right⟩,
      div_nonneg a c.le,(div_le_one c).mpr (by linarith)⟩
  · left
    have pt := (h.above t ⟨h.lt,le_rfl⟩).ne'
    have one : τ 1 = t := by simp [τ]
    have zero : τ 0 = s := by simp [τ]
    simp [u,zero,one,h.first,h.last,pt]
  · intro x hx
    have b := strict x hx
    have hp := h.above _ ⟨b.1,b.2.le⟩
    have hn := h.below _ ⟨b.1.le,b.2⟩
    have c := sub_pos.mpr (hn.trans hp)
    exact ⟨div_pos hp c,(div_lt_one c).mpr (by linarith)⟩
  · intro x hx
    have nz := (signs x hx).2.2.ne'
    unfold u
    field_simp
    ring

theorem interpolate {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf₀ : f 0 < 0) (hg₀ : g 0 < 0) (hf₁ : 0 < f 1) (hg₁ : 0 < g 1) :
    ∃ τ u, Interpolation f g τ u := by
  rcases two_heights hf hg hf₀ hg₀ hf₁ hg₁ with ⟨t,ht,a,b⟩ | ⟨s,t,h⟩ | ⟨s,t,h⟩
  · refine ⟨fun _ => t, id,continuousOn_const,continuousOn_id,fun x hx => ⟨ht,hx⟩,
      Or.inl ⟨rfl,rfl⟩,fun x hx => hx,?_⟩
    intro x _
    simp [a,b]
  · exact interpolate_crossing hf hg h
  · obtain ⟨τ,u,hi⟩ := interpolate_crossing hg hf h
    refine ⟨τ,fun x => 1-u x,hi.time,continuousOn_const.sub hi.weight,?_,?_,?_,?_⟩
    · intro x hx
      obtain ⟨b,h₁,h₂⟩ := hi.range x hx
      exact ⟨b,by constructor <;> linarith⟩
    · rcases hi.ends with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [a,b]
    · intro x hx
      obtain ⟨a,b⟩ := hi.inside x hx
      constructor <;> linarith
    · intro x hx
      dsimp
      linarith [hi.level x hx]

end RealPath

section Supports

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Set E}

/-- The two feet are exactly the points of equality of a lower affine
support of the lifted site points. -/
structure Chord (S : Set E) where
  a : E
  b : E
  X : E
  P : ℝ
  ha : a ∈ S
  hb : b ∈ S
  distinct : a ≠ b
  bound : ∀ Q ∈ S, 2 * inner ℝ X Q - 2*P ≤ ‖Q‖^2
  first : 2 * inner ℝ X a - 2*P = ‖a‖^2
  second : 2 * inner ℝ X b - 2*P = ‖b‖^2
  exhaustive : ∀ Q ∈ S, 2 * inner ℝ X Q - 2*P = ‖Q‖^2 → Q = a ∨ Q = b

/-- Construction directly from the empty-sphere hypothesis. -/
noncomputable def emptySphere (S : Set E) (a b X : E) (r : ℝ)
    (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b)
    (empty : ∀ Q ∈ S, r^2 ≤ ‖X-Q‖^2)
    (first : ‖X-a‖^2 = r^2) (second : ‖X-b‖^2 = r^2)
    (only : ∀ Q ∈ S, ‖X-Q‖^2 = r^2 → Q = a ∨ Q = b) : Chord S where
  a := a
  b := b
  X := X
  P := (‖X‖^2-r^2)/2
  ha := ha
  hb := hb
  distinct := hne
  bound := by
    intro Q hQ
    have h := empty Q hQ
    rw [norm_sub_sq_real] at h
    linarith
  first := by rw [norm_sub_sq_real] at first; linarith
  second := by rw [norm_sub_sq_real] at second; linarith
  exhaustive := by
    intro Q hQ h
    apply only _ hQ
    rw [norm_sub_sq_real]
    linarith

namespace Chord

noncomputable def value (c : Chord S) (Q : E) := 2 * inner ℝ c.X Q - 2*c.P
noncomputable def point (c : Chord S) (u : ℝ) := (1-u) • c.a + u • c.b
noncomputable def height (c : Chord S) (u : ℝ) := (1-u)*‖c.a‖^2+u*‖c.b‖^2

theorem interpolate_value (c d : Chord S) (u : ℝ) :
    c.value (d.point u) = (1-u)*c.value d.a + u*c.value d.b := by
  unfold value point
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  ring

theorem exposed (c : Chord S) (u : ℝ) : c.value (c.point u) = c.height u := by
  rw [interpolate_value]
  unfold value height
  rw [c.first,c.second]

theorem supported (c d : Chord S) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    c.value (d.point u) ≤ d.height u := by
  rw [interpolate_value]
  exact add_le_add (mul_le_mul_of_nonneg_left (c.bound _ d.ha) (sub_nonneg.mpr hu.2))
    (mul_le_mul_of_nonneg_left (c.bound _ d.hb) hu.1)

/-- At an interior chord point every other support attaining the same
height must touch the two same site points, possibly in reverse order. -/
theorem equal_chords (c d : Chord S) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1)
    (eq : d.value (c.point u) = c.height u) :
    (c.a = d.a ∧ c.b = d.b) ∨ (c.a = d.b ∧ c.b = d.a) := by
  have ha : d.value c.a ≤ ‖c.a‖^2 := d.bound _ c.ha
  have hb : d.value c.b ≤ ‖c.b‖^2 := d.bound _ c.hb
  rw [interpolate_value] at eq
  unfold height at eq
  have aeq : d.value c.a = ‖c.a‖^2 := by
    by_contra h
    exact (add_lt_add_of_lt_of_le
      (mul_lt_mul_of_pos_left (ha.lt_of_ne h) (sub_pos.mpr hu.2))
      (mul_le_mul_of_nonneg_left hb hu.1.le)).ne eq
  have beq : d.value c.b = ‖c.b‖^2 := by
    by_contra h
    exact (add_lt_add_of_le_of_lt
      (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu.2.le))
      (mul_lt_mul_of_pos_left (hb.lt_of_ne h) hu.1)).ne eq
  rcases d.exhaustive _ c.ha aeq with h | h <;> rcases d.exhaustive _ c.hb beq with k | k
  · exact (c.distinct (h.trans k.symm)).elim
  · exact Or.inl ⟨h,k⟩
  · exact Or.inr ⟨h,k⟩
  · exact (c.distinct (h.trans k.symm)).elim

theorem value_sub (c : Chord S) (x y : E) :
    c.value x - c.value y = 2 * inner ℝ c.X (x-y) := by
  unfold value
  rw [inner_sub_right]
  ring

theorem point_ne (c : Chord S) {O : E} (hO : O ∈ S) {u L : ℝ} (below : ‖O‖^2 < L)
    (hc : c.height u = L) : c.point u ≠ O := by
  intro eq
  have lt : c.value O < L := (c.bound O hO).trans_lt below
  rw [← hc, ← c.exposed u, eq] at lt
  exact lt_irrefl _ lt

end Chord

/-- Radial projection from a site point strictly below the selected level. -/
noncomputable def radial (O Q : E) := ‖Q-O‖⁻¹ • (Q-O)

theorem radial_norm {O Q : E} (hne : Q ≠ O) : ‖radial O Q‖ = 1 := by
  rw [radial,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))

/-- The support at a point on the slice bounds the distance of every
other point of the slice on the same ray. -/
theorem radial_le (c : Chord S) {O x y : E} {L : ℝ}
    (ho : c.value O < L) (hx : c.value x = L) (hy : c.value y ≤ L)
    (yn : y ≠ O) (eq : radial O x = radial O y) :
    ‖y-O‖ ≤ ‖x-O‖ := by
  have xn : x ≠ O := fun h => ho.ne (h ▸ hx)
  have nx := norm_pos_iff.mpr (sub_ne_zero.mpr xn)
  have ny := norm_pos_iff.mpr (sub_ne_zero.mpr yn)
  have dot := congrArg (fun z => 2 * inner ℝ c.X z) eq
  change 2 * inner ℝ c.X (‖x-O‖⁻¹ • (x-O)) = 2 * inner ℝ c.X (‖y-O‖⁻¹ • (y-O)) at dot
  rw [real_inner_smul_right,real_inner_smul_right] at dot
  have rat : (c.value x-c.value O) / ‖x-O‖ = (c.value y-c.value O) / ‖y-O‖ := by
    rw [c.value_sub, c.value_sub, div_eq_mul_inv, div_eq_mul_inv]
    linarith only [dot]
  rw [div_eq_div_iff nx.ne' ny.ne',hx] at rat
  exact (mul_le_mul_iff_right₀ (sub_pos.mpr ho)).mp (rat.le.trans
    (mul_le_mul_of_nonneg_right ((sub_le_sub_iff_right (c.value O)).mpr hy) nx.le))

theorem radial_injective (c d : Chord S) {O : E} (hO : O ∈ S)
    {u v L : ℝ} (below : ‖O‖^2 < L)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (hc : c.height u = L) (hd : d.height v = L)
    (eq : radial O (c.point u) = radial O (d.point v)) :
    c.point u = d.point v := by
  have cn := c.point_ne hO below hc
  have dn := d.point_ne hO below hd
  have le := radial_le c ((c.bound _ hO).trans_lt below) ((c.exposed u).trans hc)
    ((c.supported d hv).trans hd.le) dn eq
  have ge := radial_le d ((d.bound _ hO).trans_lt below) ((d.exposed v).trans hd)
    ((d.supported c hu).trans hc.le) cn eq.symm
  unfold radial at eq
  rw [le_antisymm le ge] at eq
  have step := congrArg (fun z => ‖c.point u-O‖ • z) eq
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr cn)
  simpa only [smul_smul,mul_inv_cancel₀ hn,one_smul,sub_left_inj] using step

/-- Projected open arcs from distinct supporting pairs never intersect
even the endpoints of one another. -/
theorem projected_chords (c d : Chord S) {O : E} (hO : O ∈ S)
    {u v L : ℝ} (below : ‖O‖^2 < L)
    (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (hc : c.height u = L) (hd : d.height v = L)
    (eq : radial O (c.point u) = radial O (d.point v)) :
    (c.a = d.a ∧ c.b = d.b) ∨ (c.a = d.b ∧ c.b = d.a) := by
  have he := radial_injective c d hO below ⟨hu.1.le,hu.2.le⟩ hv hc hd eq
  exact c.equal_chords d hu (by rw [he,d.exposed,hc,hd])

/-- A path in the slice is given by the witness time and the chord
weight. The interpolation certificate carries all endpoint data. -/
structure SlicePath (C : ℝ → Chord S) (L : ℝ) where
  τ : ℝ → ℝ
  u : ℝ → ℝ
  cert : Interpolation (fun t => ‖(C t).a‖^2 - L) (fun t => ‖(C t).b‖^2 - L) τ u
  left : Continuous (fun t => (C t).a)
  right : Continuous (fun t => (C t).b)

/-- Every continuous sweep of strict edges from both feet below to
both feet above supplies a path on the level. -/
theorem path_exists (C : ℝ → Chord S) (L : ℝ)
    (left : Continuous (fun t => (C t).a)) (right : Continuous (fun t => (C t).b))
    (start : ‖(C 0).a‖^2 < L ∧ ‖(C 0).b‖^2 < L)
    (finish : L < ‖(C 1).a‖^2 ∧ L < ‖(C 1).b‖^2) :
    Nonempty (SlicePath C L) := by
  obtain ⟨τ,u,h⟩ := interpolate
    ((left.norm.pow 2).sub continuous_const) ((right.norm.pow 2).sub continuous_const)
    (sub_neg.mpr start.1) (sub_neg.mpr start.2)
    (sub_pos.mpr finish.1) (sub_pos.mpr finish.2)
  exact ⟨τ,u,h,left,right⟩

namespace SlicePath

variable {C D : ℝ → Chord S} {L : ℝ}

noncomputable def pos (p : SlicePath C L) (t : ℝ) : E := (C (p.τ t)).point (p.u t)

theorem level (p : SlicePath C L) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (C (p.τ t)).height (p.u t) = L := by
  have eq := p.cert.level t ht
  unfold Chord.height
  linarith

theorem continuous_pos (p : SlicePath C L) : ContinuousOn p.pos (Icc 0 1) :=
  ((continuousOn_const.sub p.cert.weight).smul (p.left.comp_continuousOn p.cert.time)).add
    (p.cert.weight.smul (p.right.comp_continuousOn p.cert.time))

theorem ne (p : SlicePath C L) {O : E} (hO : O ∈ S) (below : ‖O‖^2 < L)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : p.pos t ≠ O :=
  (C (p.τ t)).point_ne hO below (p.level ht)

noncomputable def draw (p : SlicePath C L) (O : E) (t : ℝ) := radial O (p.pos t)

theorem continuous_draw (p : SlicePath C L) {O : E} (hO : O ∈ S) (below : ‖O‖^2 < L) :
    ContinuousOn (p.draw O) (Icc 0 1) := by
  have cont := p.continuous_pos.sub (continuousOn_const (c := O))
  exact (cont.norm.inv₀ (fun _ ht => norm_ne_zero_iff.mpr (sub_ne_zero.mpr
    (p.ne hO below ht)))).smul cont

theorem on_sphere (p : SlicePath C L) {O : E} (hO : O ∈ S) (below : ‖O‖^2 < L)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ‖p.draw O t‖ = 1 :=
  radial_norm (p.ne hO below ht)

/-- No intersections of the interior of one path with any point of
another path having a different pair of sites. -/
theorem disjoint (p : SlicePath C L) (q : SlicePath D L)
    {O : E} (hO : O ∈ S) (below : ‖O‖^2 < L)
    (diff : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      ¬ (((C s).a = (D t).a ∧ (C s).b = (D t).b) ∨
        ((C s).a = (D t).b ∧ (C s).b = (D t).a)))
    {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    p.draw O x ≠ q.draw O y := by
  have hm : x ∈ Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2.le⟩
  intro eq
  exact diff _ (p.cert.range x hm).1 _ (q.cert.range y hy).1
    (projected_chords _ _ hO below (p.cert.inside x hx) (q.cert.range y hy).2
      (p.level hm) (q.level hy) eq)

/-- The path joins the designated endpoints when the two sites have
unique points on the level in their chosen half-lines. -/
theorem endpoints (p : SlicePath C L) (a b : E)
    (left : ∀ s ∈ Icc (0:ℝ) 1, ‖(C s).a‖^2 = L → (C s).a = a)
    (right : ∀ s ∈ Icc (0:ℝ) 1, ‖(C s).b‖^2 = L → (C s).b = b) :
    (p.pos 0 = a ∧ p.pos 1 = b) ∨ (p.pos 0 = b ∧ p.pos 1 = a) := by
  have atLeft (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (hu : p.u t = 0) : p.pos t = a := by
    have eq := p.level ht
    simp [Chord.height,hu] at eq
    simpa [pos,Chord.point,hu] using left _ (p.cert.range t ht).1 eq
  have atRight (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (hu : p.u t = 1) : p.pos t = b := by
    have eq := p.level ht
    simp [Chord.height,hu] at eq
    simpa [pos,Chord.point,hu] using right _ (p.cert.range t ht).1 eq
  rcases p.cert.ends with ⟨a₀,b₁⟩ | ⟨b₀,a₁⟩
  · exact Or.inl ⟨atLeft _ ⟨le_rfl,zero_le_one⟩ a₀, atRight _ ⟨zero_le_one,le_rfl⟩ b₁⟩
  · exact Or.inr ⟨atRight _ ⟨le_rfl,zero_le_one⟩ b₀, atLeft _ ⟨zero_le_one,le_rfl⟩ a₁⟩

end SlicePath

/-- Each signed half-line intersects a fixed sphere in at most one point. -/
theorem same_station {p u : E} (unit : ‖u‖ = 1) (orth : inner ℝ p u = 0)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (eq : ‖p + s • u‖^2 = ‖p + t • u‖^2) : s = t := by
  rw [norm_add_sq_real, norm_add_sq_real, real_inner_smul_right,
      real_inner_smul_right, orth, norm_smul, norm_smul,
      unit, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht] at eq
  nlinarith

end Supports

end Voronoi.Exponent.LiftedSlice
