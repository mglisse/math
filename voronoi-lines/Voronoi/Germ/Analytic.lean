import Voronoi.Arbitrary.Isolated
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Analytic parametrization of a regular triple and isolated fourth contacts
-/

namespace Voronoi.Germ

open Finset Exponent Exponent.Nearest Arbitrary Set Filter
open scoped Classical Topology ContDiff
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

theorem inverse {F : R3 → Z} (reg : Full F x) (h : AnalyticAt ℝ F x) :
    ∃ G : Z → R3, AnalyticAt ℝ G (F x) ∧ (∀ᶠ y in 𝓝 x, G (F y) = y) ∧
      ∀ᶠ z in 𝓝 (F x), F (G z) = z := by
  let D := fderiv ℝ F x
  have d : HasStrictFDerivAt F D x := h.hasStrictFDerivAt
  have ke : D.toLinearMap.ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr ?_
    intro v hv
    let l (t : ℝ) := x + t • v
    have e : l 0 = x := by simp [l]
    have b : HasDerivAt l v 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
    have df : HasFDerivAt F D (l 0) := by rw [e]; exact d.hasFDerivAt
    have g := df.comp_hasDerivAt 0 b
    change D v = 0 at hv
    rw [hv] at g
    exact reg l v e b g
  have rank : Module.finrank ℝ R3 = Module.finrank ℝ Z := by
    simp [Module.finrank_prod,Z]
  let i := ContinuousLinearEquiv.ofBijective D ke
    ((LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank rank).mp ke)
  have w : HasStrictFDerivAt F (i : R3 →L[ℝ] Z) x := d
  let e := w.toOpenPartialHomeomorph F
  have s : x ∈ e.source := w.mem_toOpenPartialHomeomorph_source
  exact ⟨e.symm,e.analyticAt_symm' s h w.hasFDerivAt.fderiv,
    (eventually_mem_set.mpr (e.open_source.mem_nhds s)).mono (fun _ m => e.left_inv m),
    (eventually_mem_set.mpr (e.open_target.mem_nhds (e.map_source s))).mono
      (fun _ m => e.right_inv m)⟩

attribute [local fun_prop] ContDiffAt.inner

structure Arc (L : α → Site R3) (U : Finset α) (x : R3) where
  Y : ℝ → R3
  e : R3
  analytic : AnalyticAt ℝ Y 0
  start : Y 0 = x
  develop : ∀ᶠ t in 𝓝 (0:ℝ), Y t ∈ ties L U ∧ inner ℝ e (Y t-x) = t
  recover : ∀ᶠ y in 𝓝 x, y ∈ ties L U → Y (inner ℝ e (y-x)) = y

theorem arc (h : Triple L U x) : Nonempty (Arc L U x) := by
  obtain ⟨o⟩ := order_exists h.card
  obtain ⟨v,p⟩ := o.direction h
  have r : ContDiffAt ℝ ω (o.box v x L) x := by
    unfold Order3.box Site.score Site.station
    fun_prop
  obtain ⟨G,a,b,c⟩ := inverse (o.box_full p) r.analyticAt
  rw [o.box_zero h.equal] at a c
  let g (t : ℝ) := ((0,0,t) : Z)
  have d : ContDiffAt ℝ ω g 0 := by unfold g; fun_prop
  have u := b.self_of_nhds
  rw [o.box_zero h.equal] at u
  refine ⟨G ∘ g,v,AnalyticAt.comp (f:=g) (x:=0) a d.analyticAt,u,?_,?_⟩
  · filter_upwards [d.continuousAt.eventually c] with t m
    exact ⟨o.of_box m,congrArg (fun z : Z => z.2.2) m⟩
  · filter_upwards [b] with y m e
    rw [o.box_tied e] at m
    exact m

theorem score_analytic (i : Site R3) (x : R3) : AnalyticAt ℝ i.score x := by
  have h : ContDiffAt ℝ ω i.score x := by unfold Site.score Site.station; fun_prop
  exact h.analyticAt

theorem Arc.tend (c : Arc L U x) : Tendsto c.Y (𝓝 0) (𝓝 x) := by
  simpa only [c.start] using c.analytic.continuousAt.tendsto

/-- On the equality curve of a regular triple a fourth score either agrees
on the entire germ, or can agree only at its center in a small ball. -/
theorem alternatives (h : Triple L U x) (hi : i ∈ U) (j : α) :
    (∀ᶠ y in 𝓝 x, y ∈ ties L U → (L i).score y = (L j).score y) ∨
      Isolated (ties L (insert j U)) x := by
  obtain ⟨c⟩ := arc h
  have a (k : α) : AnalyticAt ℝ (fun t => (L k).score (c.Y t)) 0 :=
    (score_analytic _ _).comp c.analytic
  have p : Tendsto (fun y => inner ℝ c.e (y-x)) (𝓝 x) (𝓝 0) := by
    simpa only [sub_self,inner_zero_right] using
      (show ContinuousAt (fun y => inner ℝ c.e (y-x)) x by fun_prop).tendsto
  rcases (a i).eventually_eq_or_eventually_ne (a j) with same|ne
  · left
    filter_upwards [c.recover,p.eventually same] with y b z e
    rwa [b e] at z
  right
  filter_upwards [c.recover,p.eventually (eventually_nhdsWithin_iff.mp ne)] with y b d e
  have g := b (sub_ties e (subset_insert j U))
  by_cases z : inner ℝ c.e (y-x) = 0
  · rw [z,c.start] at g
    exact g.symm
  have u := d (show inner ℝ c.e (y-x) ∈ ({(0:ℝ)} : Set ℝ)ᶜ from z)
  rw [g] at u
  exact (u (e i (mem_insert_of_mem hi) j (mem_insert_self _ _))).elim

/-- The feet of every continuing family lie in a plane. Its normal is
the nonzero velocity of a local parametrization. -/
theorem plane (h : Continues L T x) :
    ∃ v : R3, v ≠ 0 ∧ ∀ i ∈ T, ∀ j ∈ T,
      inner ℝ ((L i).foot x - (L j).foot x) v = 0 := by
  obtain ⟨U,_,m,w⟩ := h
  obtain ⟨c⟩ := arc m
  let v := deriv c.Y 0
  have d : HasDerivAt c.Y v 0 := c.analytic.differentiableAt.hasDerivAt
  have a : HasDerivAt (fun t => inner ℝ c.e (c.Y t-x)) (inner ℝ c.e v) 0 :=
    (innerSL ℝ c.e).hasFDerivAt.comp_hasDerivAt _ (d.sub_const x)
  have f : (fun t => inner ℝ c.e (c.Y t-x)) =ᶠ[𝓝 0] fun t => t :=
    c.develop.mono (fun _ q => q.2)
  have g := (a.congr_of_eventuallyEq f.symm).unique (hasDerivAt_id' 0)
  refine ⟨v,fun z => ?_,?_⟩
  · rw [z,inner_zero_right] at g
    exact zero_ne_one g
  intro i mi j mj
  have eq : (fun t => (L i).score (c.Y t) - (L j).score (c.Y t)) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [c.develop,c.tend.eventually w] with t u b
    exact sub_eq_zero.mpr (b u.1 i mi j mj)
  have l := (((L i).gap_deriv (L j) d).congr_of_eventuallyEq eq.symm).unique
    (hasDerivAt_const (0:ℝ) (0:ℝ))
  rwa [c.start] at l

end
end Voronoi.Germ
