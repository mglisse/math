import Voronoi.Arbitrary.TripleBox

/-!
# A continuous local parameter for regular triples
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}

/-- A curve coordinate valid on the entire local equality set. -/
structure Curve (L : α → Site R3) (U : Finset α) (x : R3) where
  Y : (α → Site R3) → ℝ → R3
  z : R3 → ℝ
  start : Y L 0 = x
  zero : z x = 0
  cont : Continuous z
  right : ∀ᶠ p : (α → Site R3) × ℝ in 𝓝 (L,0),
    Y p.1 p.2 ∈ ties p.1 U ∧ z (Y p.1 p.2) = p.2 ∧
      ContinuousAt (fun q : (α → Site R3) × ℝ => Y q.1 q.2) p
  left : ∀ᶠ y in 𝓝 x, y ∈ ties L U → Y L (z y) = y

noncomputable def Order3.Chart.curve {o : Order3 U} (c : Order3.Chart L o x) :
    Curve L U x := {
    Y := fun B t => c.solve B (0,0,t)
    z := fun y => inner ℝ c.v (y-x)
    start := c.base
    zero := by simp
    cont := by fun_prop
    right := by
      let f (z : (α → Site R3) × ℝ) : (α → Site R3) × Z := (z.1,0,0,z.2)
      have cf : Continuous f := by unfold f; fun_prop
      filter_upwards [(cf.continuousAt (x:=(L,0))).eventually c.right] with p g
      exact ⟨o.of_box g.1,congrArg (fun w : Z => w.2.2) g.1,
        g.2.comp (f:=f) (x:=p) cf.continuousAt⟩
    left := by
      have cf : Continuous (fun y : R3 => (L,y)) := by fun_prop
      filter_upwards [(cf.continuousAt (x:=x)).eventually c.left] with y g a
      change c.solve L (o.box c.v x L y) = y at g
      rwa [o.box_tied a] at g
  }

theorem Triple.curve [Fintype α] (h : Triple L U x) : Nonempty (Curve L U x) := by
  obtain ⟨o⟩ := order_exists h.card
  obtain ⟨c⟩ := o.chart h
  exact ⟨c.curve⟩

theorem interval_near {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝 (0:ℝ), P t) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Set.Icc (-r) r, P t := by
  obtain ⟨r,p,b⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  rw [Real.closedBall_eq_Icc,zero_sub,zero_add] at b
  exact ⟨r,p,fun _ e => b e⟩

namespace Curve

variable (c : Curve L U x)

theorem local_data : ∀ᶠ t in 𝓝 (0:ℝ), c.Y L t ∈ ties L U ∧ c.z (c.Y L t) = t ∧
    ContinuousAt (c.Y L) t := by
  have cf : Continuous (fun t : ℝ => (L,t)) := by fun_prop
  filter_upwards [(cf.continuousAt (x:=0)).eventually c.right] with t g
  exact ⟨g.1,g.2.1,g.2.2.comp (f:=fun t : ℝ => (L,t)) (x:=t) cf.continuousAt⟩

theorem tend : Tendsto (c.Y L) (𝓝 0) (𝓝 x) :=
  by
    have d := c.local_data.self_of_nhds.2.2.tendsto
    rw [c.start] at d
    exact d

theorem coords : Tendsto c.z (𝓝 x) (𝓝 0) := by
  rw [← c.zero]
  exact c.cont.continuousAt

theorem cover {P : R3 → Prop} (h : ∀ᶠ t in 𝓝 (0:ℝ), P (c.Y L t)) :
    ∀ᶠ y in 𝓝 x, y ∈ ties L U → P y := by
  filter_upwards [c.left,c.coords.eventually h] with y j k e
  exact j e ▸ k

theorem near {P : (α → Site R3) → R3 → Prop}
    (h : ∀ᶠ z : (α → Site R3) × R3 in 𝓝 (L,x), P z.1 z.2) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ B in 𝓝 L, ∀ t ∈ Set.Icc (-r) r,
      c.Y B t ∈ ties B U ∧ P B (c.Y B t) ∧ ContinuousAt (c.Y B) t ∧
      ContinuousAt (fun A => c.Y A t) B := by
  let f (p : (α → Site R3) × ℝ) := (p.1,c.Y p.1 p.2)
  have cf : Tendsto f (𝓝 (L,0)) (𝓝 (L,x)) := by
    have d : Tendsto f (𝓝 (L,0)) (𝓝 (L,c.Y L 0)) :=
      continuousAt_fst.prodMk_nhds c.right.self_of_nhds.2.2
    rw [c.start] at d
    exact d
  obtain ⟨V,l,W,s,b⟩ := mem_nhds_prod_iff.mp (c.right.and (cf.eventually h))
  obtain ⟨r,p,d⟩ := interval_near (eventually_mem_set.mpr s)
  refine ⟨r,p,?_⟩
  filter_upwards [l] with B hb t ht
  have q := b (show (B,t) ∈ V ×ˢ W from ⟨hb,d t ht⟩)
  have e := q.1.2.2
  exact ⟨q.1.1,q.2,e.comp (f:=fun u => (B,u)) (x:=t) (by fun_prop),
    e.comp (f:=fun A => (A,t)) (x:=B) (by fun_prop)⟩

end Curve

end Voronoi.Arbitrary
