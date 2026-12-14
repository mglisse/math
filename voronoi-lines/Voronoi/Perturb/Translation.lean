import Voronoi.Features.Generic

/-!
# Translating oriented lines and evaluating their distances
-/

namespace Voronoi.Exponent

open Set Filter Finset Nearest
open scoped Classical Topology

variable {α E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L B : α → Site E} {S T U : Finset α} {i j a b : α} {x y z : E}
variable {v w : α → E} {s t : ℝ} {m n : ℕ}

namespace Site

instance : TopologicalSpace (Site E) := TopologicalSpace.induced (fun i : Site E => (i.p,i.u)) inferInstance

theorem ext {p q : Site E} (a : p.p = q.p) (b : p.u = q.u) : p = q := by
  cases p
  cases q
  congr

theorem coordinates : Continuous (fun p : Site E => (p.p,p.u)) :=
  continuous_induced_dom (f:=fun p : Site E => (p.p,p.u))

@[fun_prop] theorem continuous_p : Continuous (fun p : Site E => p.p) :=
  coordinates.fst

@[fun_prop] theorem continuous_u : Continuous (fun p : Site E => p.u) :=
  coordinates.snd

theorem continuous_site {A : Type*} [TopologicalSpace A] {f : A → Site E}
    (p : Continuous (fun a => (f a).p)) (u : Continuous (fun a => (f a).u)) :
    Continuous f := continuous_induced_rng.mpr (p.prodMk u)

noncomputable def translate (p : Site E) (x : E) : Site E where
  p := p.p + x - inner ℝ p.u x • p.u
  u := p.u
  unit := p.unit
  orth := by
    rw [inner_sub_left,inner_add_left,p.orth,real_inner_smul_left,p.direction_sq,
      real_inner_comm p.u x]
    ring

@[simp] theorem translate_zero (p : Site E) : p.translate 0 = p := by
  refine ext ?_ rfl
  simp [translate]

@[simp] theorem translate_add (p : Site E) (x y : E) :
    (p.translate x).translate y = p.translate (x+y) := by
  refine ext ?_ rfl
  simp only [translate,inner_add_right,add_smul]
  abel

theorem translate_residual (p : Site E) (x y : E) :
    (p.translate x).residual y = p.residual (y-x) := by
  simp only [translate,residual,foot,atStation,station,inner_sub_right,sub_smul]
  abel

@[fun_prop] theorem continuous_translate (p : Site E) : Continuous p.translate := by
  apply continuous_site <;> simp only [translate] <;> fun_prop

theorem continuous_score : Continuous (fun z : Site E × E => z.1.score z.2) := by
  unfold score station
  fun_prop

noncomputable def sqDist (p : Site E) (x : E) := ‖p.residual x‖^2

theorem sqDist_deriv (p : Site E) {X : ℝ → E} (d : HasDerivAt X y t) :
    HasDerivAt (fun s => p.sqDist (X s)) (2 * inner ℝ (p.residual (X t)) y) t := by
  have e := (d.inner ℝ d).sub ((p.score_deriv d).const_mul 2)
  convert e using 1
  · funext s
    simp only [sqDist,distance,Pi.sub_apply,real_inner_self_eq_norm_sq]
  · rw [residual,inner_sub_left,real_inner_comm y (X t)]
    ring

end Site

noncomputable def translate (L : α → Site E) (v : α → E) := fun i => (L i).translate (v i)

noncomputable def travel (L : α → Site E) (v : α → E) (t : ℝ) :=
  translate L (fun i => t • v i)

theorem translate_cont (L : α → Site E) : Continuous (translate L) :=
  continuous_pi fun i => (L i).continuous_translate.comp (continuous_apply i)

@[simp] theorem translate_zero (L : α → Site E) : translate L 0 = L :=
  funext fun _ => Site.translate_zero _

theorem travel_sq (L : α → Site E) (v : α → E) (t : ℝ) (i : α) (x : E) :
    (travel L v t i).sqDist x = (L i).sqDist (x - t • v i) := by
  simp only [travel,translate,Site.sqDist,Site.translate_residual]

end Voronoi.Exponent
