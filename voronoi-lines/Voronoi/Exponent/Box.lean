import Voronoi.Exponent.Passage

/-!
# A comparison test on a box with affine coordinates

The same argument is used in the close cases of §§5 and 7. A single
second witness and the continuous heights of first witnesses suffice.
The root itself requires no continuous selection.
-/

namespace Voronoi.Exponent

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Queries in the original Euclidean space and three affine coordinates.
Only the reading maps are required to be affine in the proof. -/
structure Box (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  O : E
  t : E →L[ℝ] ℝ
  y : E →L[ℝ] ℝ
  x : E →L[ℝ] ℝ
  point : ℝ → ℝ → ℝ → E
  readT : ∀ u v w, t (point u v w - O) = u
  readY : ∀ u v w, y (point u v w - O) = v
  readX : ∀ u v w, x (point u v w - O) = w
  recover : ∀ X, point (t (X-O)) (y (X-O)) (x (X-O)) = X

namespace Box

variable {q : Box E} {a b c d : Site E} {θ r w L v t y x : ℝ}

noncomputable def time (q : Box E) (X : E) := q.t (X-q.O)
noncomputable def height (q : Box E) (X : E) := q.y (X-q.O)
noncomputable def width (q : Box E) (X : E) := q.x (X-q.O)
noncomputable def F (q : Box E) (i : Site E) (t y x : ℝ) := i.score (q.point t y x)

@[simp] theorem time_at (q : Box E) (t y x : ℝ) :
    q.time (q.point t y x) = t := q.readT _ _ _
@[simp] theorem height_at (q : Box E) (t y x : ℝ) :
    q.height (q.point t y x) = y := q.readY _ _ _
@[simp] theorem width_at (q : Box E) (t y x : ℝ) :
    q.width (q.point t y x) = x := q.readX _ _ _
@[simp] theorem back (q : Box E) (X : E) :
    q.point (q.time X) (q.height X) (q.width X) = X := q.recover _

def First (q : Box E) (a b c d : Site E) (w t y : ℝ) : Prop :=
  ∃ x ∈ Icc (-w) w, q.F b t y x = q.F a t y x ∧ q.F c t y x < q.F b t y x ∧
    q.F d t y x < q.F b t y x
def Second (q : Box E) (a b c d : Site E) (w t y : ℝ) : Prop :=
  ∃ x ∈ Icc (-w) w, q.F d t y x = q.F c t y x ∧ q.F b t y x < q.F c t y x ∧
    q.F a t y x < q.F c t y x

/-- All the crossing and barrier hypotheses on one fiber. -/
structure Ordered (q : Box E) (a b c d : Site E) (w t y : ℝ) : Prop where
  ba : Crossing.Up (fun x => q.F b t y x - q.F a t y x) (-w) w
  ca : Crossing.Up (fun x => q.F c t y x - q.F a t y x) (-w) w
  bc : Crossing.Up (fun x => q.F b t y x - q.F c t y x) (-w) w
  dc : Crossing.Up (fun x => q.F d t y x - q.F c t y x) (-w) w
  db : Crossing.Up (fun x => q.F d t y x - q.F b t y x) (-w) w
  left : q.F b t y (-w) < q.F c t y (-w)
  right : q.F c t y w < q.F b t y w

namespace Ordered

variable (h : Ordered q a b c d w t y)
include h

theorem interior (hx : x ∈ Icc (-w) w) (tie : q.F b t y x = q.F c t y x) :
    x ∈ Ioo (-w) w := by
  exact ⟨hx.1.lt_of_ne (by rintro rfl; exact h.left.ne tie),
    hx.2.lt_of_ne (by rintro rfl; exact h.right.ne' tie)⟩

theorem first (win : First q a b c d w t y) (hx : x ∈ Icc (-w) w)
    (tie : q.F b t y x = q.F c t y x) :
    q.F b t y x < q.F a t y x ∧ q.F d t y x < q.F b t y x := by
  obtain ⟨u,hu,atU,pu,du⟩ := win
  have xu : x < u := by
    by_contra! hle
    have e := (h.bc.restrict hu.1 hx.2).positive hle (sub_pos.mpr pu)
    exact e.ne (sub_eq_zero.mpr tie).symm
  obtain ⟨hi,_,lo⟩ := Crossing.left_pattern (A:=q.F a t y) (B:=q.F b t y)
    (C:=q.F c t y) (D:=q.F d t y) xu (h.ba.restrict hx.1 hu.2)
    (h.db.restrict hx.1 hu.2) atU du tie
  exact ⟨hi,lo.trans_eq tie.symm⟩

theorem second (win : Second q a b c d w t y) :
    ∃ z ∈ Ioo (-w) w, q.F b t y z = q.F c t y z ∧ q.F a t y z < q.F b t y z ∧
      q.F b t y z < q.F d t y z := by
  obtain ⟨u,hu,atU,bu,au⟩ := win
  have up := h.bc.restrict hu.1 le_rfl
  obtain ⟨z,hz,hg⟩ := intermediate_value_Icc hu.2 up.cont
    ⟨(sub_neg.mpr bu).le,(sub_pos.mpr h.right).le⟩
  have tie := sub_eq_zero.mp hg
  have uz : u < z := hz.1.lt_of_ne (by rintro rfl; exact bu.ne tie)
  have mid := h.interior ⟨hu.1.trans hz.1,hz.2⟩ tie
  obtain ⟨lo,_,hi⟩ := Crossing.right_pattern (A:=q.F a t y) (B:=q.F b t y)
    (C:=q.F c t y) (D:=q.F d t y) uz (h.ca.restrict hu.1 hz.2)
    (h.dc.restrict hu.1 hz.2) atU au tie
  exact ⟨z,mid,tie,lo,tie.trans_lt hi⟩

end Ordered

def Acute (i b c : Site E) (X : E) : Prop :=
  b.score X = c.score X → i.score X = b.score X →
    0 < inner ℝ (i.foot X-b.foot X) (i.foot X-c.foot X)

structure Test (q : Box E) (a b c d : Site E) (θ r w L v : ℝ) : Prop where
  radius : 0 < r
  speed : 0 < v
  timeBudget : L*(w-(-w)) < r*v
  order : ∀ t ∈ Icc (θ-r) (θ+r), ∀ y ∈ Icc (-w) w, Ordered q a b c d w t y
  acute : ∀ t ∈ Icc (θ-r) (θ+r), ∀ y ∈ Icc (-w) w, ∀ x ∈ Icc (-w) w,
    Acute a b c (q.point t y x) ∧ Acute d b c (q.point t y x)
  velocity : ∀ t ∈ Icc (θ-r) (θ+r), ∀ y ∈ Icc (-w) w, ∀ x ∈ Icc (-w) w,
    let X := q.point t y x
    b.score X = c.score X →
      |q.t (Flow.field b c X)| ≤ L ∧ v ≤ q.y (Flow.field b c X)

variable {p : ℝ → E}

def domain (q : Box E) (p : ℝ → E) (θ r w : ℝ) : Set ℝ :=
  {s | |q.time (p s) - θ| < r ∧ q.height (p s) ∈ Ioo (-w) w ∧
       q.width (p s) ∈ Ioo (-w) w}

theorem continuous_affine (u : E →L[ℝ] ℝ) (O : E) (h : Continuous p) :
    Continuous (fun s => u (p s - O)) := u.continuous.comp (h.sub continuous_const)

theorem domain_open (q : Box E) (θ r w : ℝ) (cp : Continuous p) :
    IsOpen (q.domain p θ r w) := by
  have ct := continuous_affine q.t q.O cp
  have cy := continuous_affine q.y q.O cp
  have cx := continuous_affine q.x q.O cp
  exact (isOpen_lt (ct.sub continuous_const).abs continuous_const).inter
    ((isOpen_Ioo.preimage cy).inter (isOpen_Ioo.preimage cx))

theorem domain_bounds (cp : Continuous p) {s : ℝ} (hs : s ∈ closure (q.domain p θ r w)) :
    q.time (p s) ∈ Icc (θ-r) (θ+r) ∧ q.height (p s) ∈ Icc (-w) w ∧
    q.width (p s) ∈ Icc (-w) w := by
  have ct := continuous_affine q.t q.O cp
  have cy := continuous_affine q.y q.O cp
  have cx := continuous_affine q.x q.O cp
  let V := {s | q.time (p s) ∈ Icc (θ-r) (θ+r) ∧ q.height (p s) ∈ Icc (-w) w ∧
    q.width (p s) ∈ Icc (-w) w}
  have closed : IsClosed V := (isClosed_Icc.preimage ct).inter
    ((isClosed_Icc.preimage cy).inter (isClosed_Icc.preimage cx))
  have sub : q.domain p θ r w ⊆ V := by
    intro z hz
    obtain ⟨l,u⟩ := abs_lt.mp hz.1
    exact ⟨⟨by linarith,by linarith⟩,Ioo_subset_Icc_self hz.2.1,Ioo_subset_Icc_self hz.2.2⟩
  exact closure_minimal sub closed hs

theorem Test.strip (h : Test q a b c d θ r w L v)
    (flow : Flow.Solves b c p) (tie : b.score (p 0) = c.score (p 0))
    (start : 0 ∈ q.domain p θ r w) (init : q.time (p 0) = θ) :
    Passage.Strip (q.domain p θ r w) (fun s => q.time (p s)) (fun s => q.height (p s))
      r (-w) w L v := by
  have cp : Continuous p := continuous_iff_continuousAt.mpr fun s => (flow s).continuousAt
  refine ⟨q.domain_open θ r w cp,start,start.2.1,?_,?_,
    (continuous_affine q.t q.O cp).continuousOn,(continuous_affine q.y q.O cp).continuousOn,
    ?_,h.speed,h.timeBudget⟩
  · intro s hs
    obtain ⟨⟨l,u⟩,height,_⟩ := domain_bounds cp hs
    rw [init,abs_le]
    exact ⟨⟨by linarith,by linarith⟩,height⟩
  · intro s hs center hi
    rw [init] at center
    obtain ⟨ht,hy,hx⟩ := domain_bounds cp hs
    refine ⟨center,hi,(h.order _ ht _ hy).interior hx ?_⟩
    rw [F,F,back]
    exact Flow.stays flow tie s
  · intro s hs
    obtain ⟨ht,hy,hx⟩ := domain_bounds cp (subset_closure hs)
    have z := h.velocity _ ht _ hy _ hx
    dsimp only at z
    rw [back] at z
    have dt : HasDerivAt (fun z => q.time (p z)) (q.t (Flow.field b c (p s))) s :=
      q.t.hasFDerivAt.comp_hasDerivAt _ ((flow s).sub_const q.O)
    have dy : HasDerivAt (fun z => q.height (p z)) (q.y (Flow.field b c (p s))) s :=
      q.y.hasFDerivAt.comp_hasDerivAt _ ((flow s).sub_const q.O)
    refine ⟨dt.differentiableAt,dy.differentiableAt,?_⟩
    rw [dt.deriv,dy.deriv]
    exact z (Flow.stays flow tie s)

/-- The crossing contradiction in an affine chart. -/
theorem Test.exclude (h : Test q a b c d θ r w L v)
    (lo : -1 < inner ℝ b.u c.u) (hi : inner ℝ b.u c.u < 1)
    (g : ℝ → ℝ) (cont : ContinuousOn g (Icc (θ-r) (θ+r)))
    (first : ∀ t ∈ Icc (θ-r) (θ+r), g t ∈ Ioo (-w) w ∧ First q a b c d w t (g t))
    (h₂ : y ∈ Ioo (-w) w) (second : Second q a b c d w θ y) : False := by
  have center : θ ∈ Icc (θ-r) (θ+r) :=
    ⟨sub_le_self _ h.radius.le,le_add_of_nonneg_right h.radius.le⟩
  obtain ⟨x,hx,tie,lower,higher⟩ :=
    (h.order _ center _ (Ioo_subset_Icc_self h₂)).second second
  obtain ⟨p,hp,flow⟩ := Flow.exists_flow b c (q.point θ y x) lo hi
  have start : 0 ∈ q.domain p θ r w := by
    change |q.time (p 0)-θ| < r ∧ q.height (p 0) ∈ Ioo (-w) w ∧ q.width (p 0) ∈ Ioo (-w) w
    rw [hp,time_at,height_at,width_at,sub_self,abs_zero]
    exact ⟨h.radius,h₂,hx⟩
  have init : q.time (p 0) = θ := by rw [hp,time_at]
  have equality : b.score (p 0) = c.score (p 0) := by rw [hp]; exact tie
  have cp : Continuous p := continuous_iff_continuousAt.mpr fun s => (flow s).continuousAt
  have angle {s : ℝ} (hs : s ∈ closure (q.domain p θ r w)) :
      Acute a b c (p s) ∧ Acute d b c (p s) := by
    obtain ⟨ht,hy,hw⟩ := domain_bounds cp hs
    simpa only [back] using h.acute _ ht _ hy _ hw
  have strip := h.strip flow equality start init
  refine Passage.crossing_impossible a d flow equality (fun _ hs => (angle hs).1)
    (fun _ hs => (angle hs).2) strip g ?_ ?_ ?_ ?_
  · simpa only [init] using cont
  · intro t ht
    rw [init] at ht
    exact (first t ht).1
  · rw [hp]
    exact ⟨lower,higher⟩
  · intro s hs height
    obtain ⟨ht,hy,hw⟩ := domain_bounds cp hs
    have e := (first _ ht).2
    rw [← height] at e
    have pat := (h.order _ ht _ hy).first e hw (by
      rw [F,F,back]; exact Flow.stays flow equality s)
    simpa only [F,back] using pat

end Box

end Voronoi.Exponent
