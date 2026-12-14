import Voronoi.Exponent.SideSelection

/-!
# A comparison plane for two labels

The plane can depend on the pair under consideration. Its slope is
zero on the smaller side. On the other side the normal comes from
one of the two reference feet.
-/

namespace Voronoi.Exponent.NearFoot

open Set Finset Count Height Nearest Local
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E} {N X Y T O : E} {i j o : Finset S.label} {x y : S.label}
variable {α θ η κ ζ δ ρ ξ d t ω τ ε K : ℝ} {q n m l D : ℕ}
variable {u : Node S N} {G : TestGraph S q} {A : Annuli n κ}
variable {s : Scale E} {f g : Frame E}

structure Plane (u : Node S N) (τ d : ℝ) where
  s : Scale E
  axis : s.N = N
  wide : τ*d ≤ s.D
  O : E
  start : ‖h N O-u.O‖ ≤ u.core
  L : E
  bound : s.D*‖L‖ ≤ 1200
  P : E
  M : E
  pn : ‖P‖ = 1
  mn : ‖M‖ = 1
  margin : 1/10000000 ≤ |inner ℝ P M|
  normal : ∀ X, z N X = 0 → inner ℝ (lift N L X s.D) M = 0

namespace Plane

variable (v : Plane u τ d)

noncomputable def U (g : Frame E) := lift N v.L g.T v.s.D
noncomputable def V (g : Frame E) := lift N v.L g.e v.s.D
noncomputable def ray (g : Frame E) := Frame.direction (v.U g)
def Close (X : E) (ω : ℝ) :=
  |z N X-inner ℝ (h N X) v.L| ≤ ω/v.s.D * ‖h N X‖

include v

theorem unit : ‖N‖ = 1 := v.axis ▸ v.s.unit

theorem size (p : ‖X‖ = 1) : ‖lift N v.L X v.s.D‖ ≤ 1201 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos v.s.pos,p,v.unit,mul_one]
  have b := abs_real_inner_le_norm X v.L
  rw [p,one_mul] at b
  linarith only [mul_le_mul_of_nonneg_left b v.s.pos.le,v.bound]

theorem speed (ng : g.N = N) : 1 ≤ ‖v.U g‖ := by
  have eq := axis_bound g.normT (v.U g)
  rwa [U,lift,inner_add_left,real_inner_smul_left,show inner ℝ N g.T = 0 by rw [← ng,g.NT],mul_zero,
    add_zero,g.TT,abs_one] at eq

theorem ray_unit (ng : g.N = N) : ‖v.ray g‖ = 1 :=
  Frame.dir_unit (zero_lt_one.trans_le (v.speed ng))

theorem axes (ng : g.N = N) :
    ∃ (f : Frame E) (a b : ℝ), f.N = v.P ∧ Transverse f (v.ray g) a b ∧
      1 ≤ 100000000*a ∧ 1/20000000 ≤ inner ℝ f.e (v.V g) := by
  have perp : inner ℝ (v.U g) v.M = 0 := v.normal _ (by rw [← ng,alt,g.NT])
  have pu := zero_lt_one.trans_le (v.speed ng)
  have dir : v.U g = ‖v.U g‖ • v.ray g := Frame.dir_eq pu
  have zero : inner ℝ (v.ray g) v.M = 0 := by
    rw [ray,Frame.direction,real_inner_smul_left,perp,mul_zero]
  have pm : 0 < |inner ℝ v.P v.M| := lt_of_lt_of_le (by norm_num) v.margin
  obtain ⟨f,a,b,fn,sgn,c,h⟩ :=
    g.separated_axes v.pn (v.ray_unit ng) zero pm (v.V g)
  rw [v.mn] at h
  refine ⟨f,a,b,fn,c,by linarith only [h,v.margin],?_⟩
  have pe : inner ℝ (v.U g) f.e = 0 := by
    rw [dir,real_inner_smul_left,c.eq,inner_add_left,real_inner_smul_left,
      real_inner_smul_left,f.Te,f.Ne]; ring
  have pt : inner ℝ (v.U g) f.T ≠ 0 := by
    rw [dir,real_inner_smul_left,c.eq,inner_add_left,real_inner_smul_left,
      real_inner_smul_left,f.TT,f.NT,mul_zero,add_zero,mul_one]
    exact (mul_pos pu c.pos).ne'
  have ee : inner ℝ (v.U g) g.e = 0 := by
    rw [U,lift,inner_add_left,real_inner_smul_left,show inner ℝ N g.e = 0 by rw [← ng,g.Ne],g.Te]; ring
  have ev : inner ℝ (v.V g) g.e = 1 := by
    rw [V,lift,inner_add_left,real_inner_smul_left,show inner ℝ N g.e = 0 by rw [← ng,g.Ne],g.ee]; ring
  have l := plane_margin f g.norme ee ev pe pt perp (v.normal _ (by rw [← ng,alt,g.Ne]))
  rw [fn,v.mn,real_inner_comm f.e (v.V g),abs_of_nonneg sgn] at l
  linarith only [l,v.margin]

theorem secant (b : Accuracy ξ ω τ ρ ζ)
    (margin : 1/20000000 ≤ inner ℝ f.e (v.V g)) (p : 0 ≤ t)
    (eq : h N X = t • g.e) (slope : v.Close X ω) :
    1/10000000000000000*‖v.s.chart X‖ ≤ inner ℝ f.e (v.s.chart X) := by
  have h : ‖v.s.chart X-(t/v.s.D) • v.V g‖ ≤ ω*(t/v.s.D) := by
    unfold V
    have m := lift_secant (s:=v.s) (L:=v.L) (δ:=ω) (X:=X) (x:=t)
      (by rw [v.axis]; exact eq) p g.norme (by rw [v.axis]; exact slope)
    rwa [v.axis] at m
  unfold V at margin
  exact usable f.norme (div_nonneg p v.s.pos.le) (by norm_num)
    (v.size g.norme) (by linarith only [margin,b.omega]) h

end Plane
end Voronoi.Exponent.NearFoot
