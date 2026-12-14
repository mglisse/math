import Voronoi.Arbitrary.Inversion

/-!
# Local coordinates on a triple for all nearby line data
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}

abbrev Data (α : Type) := α → R3 × R3

def raw (L : α → Site R3) : Data α := fun i => ((L i).p,(L i).u)

theorem raw_cont : Continuous (@raw α) :=
  continuous_pi fun i => Site.coordinates.comp (continuous_apply i)

noncomputable def poly (p : R3 × R3) (y : R3) :=
  inner ℝ p.1 y - inner ℝ p.1 p.1 / 2 + (inner ℝ p.2 y)^2 / 2

theorem poly_raw (L : α → Site R3) (i : α) (y : R3) :
    poly (raw L i) y = (L i).score y := by
  simp only [raw,poly,real_inner_self_eq_norm_sq,Site.score,Site.station]

namespace Order3

variable (o : Order3 U)

noncomputable def box (v x : R3) (L : α → Site R3) (y : R3) : Z :=
  ((L o.j).score y - (L o.i).score y,
   (L o.k).score y - (L o.i).score y,inner ℝ v (y-x))

theorem box_cont (v x : R3) (L : α → Site R3) : Continuous (o.box v x L) := by
  unfold box
  exact ((score_cont _).sub (score_cont _)).prodMk
    (((score_cont _).sub (score_cont _)).prodMk (by fun_prop))

theorem box_tied (h : y ∈ ties L U) : o.box v x L y = (0,0,inner ℝ v (y-x)) := by
  obtain ⟨a,b⟩ := o.tied.mp h
  simp only [box,a,b,sub_self]

theorem box_zero (h : x ∈ ties L U) : o.box v x L x = 0 := by
  rw [o.box_tied h,sub_self,inner_zero_right]
  rfl

theorem of_box {t : ℝ} (h : o.box v x L y = (0,0,t)) : y ∈ ties L U := by
  obtain ⟨a,b,c⟩ := (show _ ∧ _ ∧ _ by simpa only [box,Prod.mk.injEq] using h)
  exact o.tied.mpr ⟨sub_eq_zero.mp a,sub_eq_zero.mp b⟩

theorem box_full (h : o.Independent L x v) : Full (o.box v x L) x := by
  intro f w eq dh zero
  have g : HasDerivAt (fun t => inner ℝ v (f t - x)) (inner ℝ v w) 0 :=
    (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt _ (dh.sub_const x)
  have e := (pair_deriv ((L o.j).gap_deriv (L o.i) dh)
    (pair_deriv ((L o.k).gap_deriv (L o.i) dh) g)).unique zero
  rw [eq] at e
  exact h w (congrArg Prod.fst e) (congrArg (fun z => z.2.1) e) (congrArg (fun z => z.2.2) e)

noncomputable def rawBox (v x : R3) (a : Data α) (y : R3) : Z :=
  (poly (a o.j) y - poly (a o.i) y,poly (a o.k) y - poly (a o.i) y,inner ℝ v (y-x))

theorem rawBox_eq (L : α → Site R3) : o.rawBox v x (raw L) = o.box v x L := by
  funext y
  simp only [rawBox,poly_raw,box]

structure Chart (L : α → Site R3) (o : Order3 U) (x : R3) where
  v : R3
  solve : (α → Site R3) → Z → R3
  base : solve L 0 = x
  right : ∀ᶠ z : (α → Site R3) × Z in 𝓝 (L,0),
    o.box v x z.1 (solve z.1 z.2) = z.2 ∧
    ContinuousAt (fun w : (α → Site R3) × Z => solve w.1 w.2) z
  left : ∀ᶠ z : (α → Site R3) × R3 in 𝓝 (L,x),
    solve z.1 (o.box v x z.1 z.2) = z.2

attribute [local fun_prop] ContDiffAt.inner

theorem chart_with [Fintype α] (h : Triple L U x) (e : o.Independent L x v) :
    ∃ c : Chart L o x, c.v = v := by
  have rank : Full (o.rawBox v x (raw L)) x := by rw [rawBox_eq]; exact o.box_full e
  have smooth : ContDiffAt ℝ 1 (fun z : Data α × R3 => o.rawBox v x z.1 z.2) (raw L,x) := by
    unfold rawBox poly
    fun_prop
  obtain ⟨G,eq,r,l⟩ := box_inverse rank smooth
  rw [o.rawBox_eq,o.box_zero h.equal] at eq r
  refine ⟨⟨v,fun B z => G (raw B) z,eq,?_,?_⟩,rfl⟩
  · have c : Continuous (fun q : (α → Site R3) × Z => (raw q.1,q.2)) :=
      (raw_cont.comp continuous_fst).prodMk continuous_snd
    filter_upwards [c.continuousAt.eventually r] with p g
    exact ⟨by rw [← o.rawBox_eq]; exact g.1,g.2.comp (f:=fun q : (α → Site R3) × Z => (raw q.1,q.2)) (x:=p) c.continuousAt⟩
  · have c : Continuous (fun q : (α → Site R3) × R3 => (raw q.1,q.2)) :=
      (raw_cont.comp continuous_fst).prodMk continuous_snd
    filter_upwards [c.continuousAt.eventually l] with p g
    rw [← o.rawBox_eq]
    exact g

theorem chart [Fintype α] (h : Triple L U x) : Nonempty (Chart L o x) := by
  obtain ⟨_,e⟩ := o.direction h
  obtain ⟨c,_⟩ := o.chart_with h e
  exact ⟨c⟩

end Order3

end Voronoi.Arbitrary
