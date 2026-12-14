import Voronoi.Arbitrary.Continuing

/-!
# Paths across a local chart and limits of exact features
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}

theorem reach {g : ℝ → R3} (cont : ContinuousOn g (Set.Icc 0 1))
    (start : g 0 = y) (stop : g 1 = z)
    (wins : ∀ t ∈ Set.Ico (0:ℝ) 1, Exact L S (g t)) (hy : y ∈ component L S p) :
    z ∈ closure (component L S p) ∧ (Exact L S z → z ∈ component L S p) := by
  have pass : g '' Set.Ico (0:ℝ) 1 ⊆ region L S := by
    rintro _ ⟨t,ht,rfl⟩
    exact wins t ht
  have cl := closure_Ico (zero_ne_one : (0:ℝ) ≠ 1)
  have joined := isPreconnected_Ico.image g (cont.mono Set.Ico_subset_Icc_self)
  have fm : y ∈ g '' Set.Ico (0:ℝ) 1 := ⟨0,⟨le_rfl,zero_lt_one⟩,start⟩
  unfold component at hy ⊢
  rw [connectedComponentIn_eq hy]
  constructor
  · apply closure_mono (joined.subset_connectedComponentIn fm pass)
    rw [← cl] at cont
    exact cont.image_closure ⟨1,by rw [cl]; exact ⟨zero_le_one,le_rfl⟩,stop⟩
  · intro w
    have incl : g '' Set.Icc (0:ℝ) 1 ⊆ region L S := by
      rintro _ ⟨t,ht,rfl⟩
      rcases ht.2.eq_or_lt with rfl|b
      · rw [stop]
        exact w
      · exact pass ⟨_,⟨ht.1,b⟩,rfl⟩
    exact (isPreconnected_Icc.image g cont).subset_connectedComponentIn
      ⟨0,⟨le_rfl,zero_le_one⟩,start⟩ incl ⟨1,⟨zero_le_one,le_rfl⟩,stop⟩

theorem positive_along {f : ℝ → ℝ} (c : ContinuousOn f (Set.Icc (0:ℝ) 1))
    (start : 0 < f 0) (nz : ∀ t ∈ Set.Ico (0:ℝ) 1, f t ≠ 0)
    (ht : t ∈ Set.Ico (0:ℝ) 1) : 0 < f t := by
  by_contra! h
  obtain ⟨u,i,e⟩ := intermediate_value_Icc' ht.1
    (c.mono (Set.Icc_subset_Icc_right ht.2.le)) (show (0:ℝ) ∈ Set.Icc (f t) (f 0) from ⟨h,start.le⟩)
  exact nz _ ⟨i.1,i.2.trans_lt ht.2⟩ e

def Incident (L : α → Site R3) (S : Finset α) (x : R3) :=
  ∀ p, x ∈ closure (component L S p) → ∀ᶠ z in 𝓝 x,
    (Weak L S z → z ∈ closure (component L S p)) ∧ (Exact L S z → z ∈ component L S p)

theorem Incident.unique (h : Incident L S x) (q : x ∈ closure (component L S p))
    (w : x ∈ closure (component L S y)) : component L S p = component L S y := by
  obtain ⟨z,k,m⟩ := mem_closure_iff_nhds.mp w _ (h p q)
  have a : z ∈ component L S p := k.2 (member_exact m)
  exact (connectedComponentIn_eq a).trans (connectedComponentIn_eq m).symm

theorem Order3.Chart.join {o : Order3 U} (c : Order3.Chart L o x)
    (h : x ∈ ties L U) {P : R3 → Prop} (localP : ∀ᶠ y in 𝓝 x, P y) :
    ∃ V ∈ 𝓝 x, ∀ y ∈ V, ∀ z ∈ V, ∃ g : ℝ → R3,
      ContinuousOn g (Set.Icc 0 1) ∧ g 0 = y ∧ g 1 = z ∧ ∀ t ∈ Set.Icc (0:ℝ) 1,
        P (g t) ∧ o.box c.v x L (g t) =
          (1-t) • o.box c.v x L y + t • o.box c.v x L z := by
  let D := o.box c.v x L
  let Q := c.solve L
  have q : ∀ᶠ u in 𝓝 (0:Z), D (Q u) = u ∧ ContinuousAt Q u := by
    have f : Continuous (fun t : Z => (L,t)) := by fun_prop
    filter_upwards [(f.continuousAt (x:=0)).eventually c.right] with t b
    exact ⟨b.1,b.2.comp (f:=fun a => (L,a)) (x:=t) f.continuousAt⟩
  have cv : Tendsto Q (𝓝 0) (𝓝 x) := by
    have e := q.self_of_nhds.2.tendsto
    rw [show Q 0 = x from c.base] at e
    exact e
  obtain ⟨r,p,b⟩ := Metric.mem_nhds_iff.mp (q.and (cv.eventually localP))
  have g : ∀ᶠ y in 𝓝 x, Q (D y) = y := by
    have f : Continuous (fun t : R3 => (L,t)) := by fun_prop
    exact (f.continuousAt (x:=x)).eventually c.left
  have e : D x = 0 := o.box_zero h
  have d : D ⁻¹' Metric.ball 0 r ∈ 𝓝 x :=
    (o.box_cont c.v x L).continuousAt.preimage_mem_nhds
      (show Metric.ball 0 r ∈ 𝓝 (D x) by rw [e]; exact Metric.ball_mem_nhds _ p)
  refine ⟨_,inter_mem g d,?_⟩
  rintro y ⟨sy,hy⟩ z ⟨sz,hz⟩
  let f (t : ℝ) := (1-t) • D y + t • D z
  have in_ball (t) (ht : t ∈ Set.Icc (0:ℝ) 1) :=
    b (a:=f t) (convex_ball (0:Z) r (x:=D y) hy (y:=D z) hz
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _))
  have con : Continuous f := by unfold f; fun_prop
  refine ⟨Q ∘ f,fun t ht =>
    ((in_ball _ ht).1.2.comp con.continuousAt).continuousWithinAt,?_,?_,
    fun t ht => ⟨(in_ball t ht).2,(in_ball t ht).1.1⟩⟩
  · simpa only [f,Function.comp_apply,sub_zero,one_smul,zero_smul,add_zero] using sy
  · simpa only [f,Function.comp_apply,sub_self,one_smul,zero_smul,zero_add] using sz

end Voronoi.Arbitrary
