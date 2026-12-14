import Voronoi.Exponent.SideWindow

/-!
# The numerical hypotheses for the common slice
-/

namespace Voronoi.Exponent.NearFoot

open Set Finset Count Height Nearest Local
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E} {N X Y T O : E} {i j o : Finset S.label} {x y : S.label}
variable {α θ η κ ζ δ ρ ξ d t ω τ ε K : ℝ} {q n b l D : ℕ}
variable {u : Node S N} {G : TestGraph S q} {A : Annuli n κ}
variable {s : Scale E} {f g : Frame E}

/-- A list of point queries on a small graph. References and scales
are retained from the original marks. The selected queries need only
win strictly on the graph. Their radial parameters may be prescribed
independently, provided the indicated direction bounds hold. -/
structure Visit (G : TestGraph S q) (u : Node S N) (A : Annuli n κ)
    (d ρ ζ : ℝ) where
  pd : 0 < d
  pos : 0 < ρ
  tiny : ρ ≤ 1/1000000000000000
  pz : 0 < ζ
  core : A.core = u.core
  cap : ∀ k, A.hi k ≤ ζ*d
  scale : G.J → ℝ
  scale_min : ∀ j, d ≤ scale j
  ref : G.J → E
  start : G.edge → E
  inside : ∀ e, ‖h N (start e)-u.O‖ ≤ u.core
  pick : Fin n → G.edge → E
  radius : Fin n → G.edge → ℝ
  dist : ∀ k e, radius k e ∈ Icc (A.lo k) (A.hi k)
  edge : G.J → G.edge
  second : ∀ j, G.m (edge j) = j
  base : G.edge

namespace Visit

variable (a : Visit G u A d ρ ζ)
abbrev root := a.start a.base
abbrev anchor (j : G.J) := a.start (a.edge j)
noncomputable def z0 := z N a.root
noncomputable def L (j : G.J) := slope N (a.ref j)
noncomputable def error (j : G.J) := (3*(40*ρ)*(1+6/(1/400)))/((1/400)*a.scale j)

def Window (X : E) := ‖h N X-u.O‖ ≤ ρ*d ∧ |z N X-a.z0| ≤ ρ

def Allowed (e : G.edge) (X : E) :=
  a.Window X ∧ Mixed.Win G.A G.B (G.l e) (G.m e) X

structure Valid : Prop where
  unit : ‖N‖ = 1
  left : ∀ i, |z N (G.A i).u| ≤ ρ*d
  low : 1/3 ≤ z N a.root
  near : ‖h N a.root‖ ≤ 2*ρ*d
  foot : ∀ i, ‖(G.A i).foot a.root‖ ≤ 6*(ρ*d)
  initial : ∀ e, a.Allowed e (a.start e)
  outer : ∀ k e, a.Allowed e (a.pick k e)
  rise : 1 ≤ κ → ∀ k e, |z N (a.pick k e)-a.z0| * d ≤ 5000*a.radius k e
  chord : ∀ {X Y}, a.Window X → a.Window Y → ∀ i j,
    Approx N ((G.B j).foot X-(G.A i).foot Y) (a.L j) (a.error j)
  upper : ∀ j, a.scale j*‖a.L j‖ ≤ 1200

structure Small : Prop where
  tiny : ∀ j, a.scale j ≤ 1/10000
  lower : ∀ j, 1/400 ≤ a.scale j*‖a.L j‖

include a
theorem loose : ρ ≤ 1/10000 := by linarith only [a.tiny]

theorem scale_pos (j) : 0 < a.scale j := a.pd.trans_le (a.scale_min _)

theorem slope_flat (p : a.Valid) (j) : z N (a.L j) = 0 := by
  rw [L,Height.slope,map_smul,Height.right p.unit,smul_zero]

end Visit

namespace Batch

/-- For exact marks the points themselves form the required list. -/
noncomputable def visit (a : Batch G u A d ρ ζ) : Visit G u A d ρ ζ where
  pd := a.pd
  pos := a.pos
  tiny := a.tiny
  pz := a.pz
  core := a.core
  cap := a.cap
  scale := a.scale
  scale_min := a.scale_min
  ref := a.ref
  start e := S.X (a.start e)
  inside := a.inside
  pick k e := S.X (a.pick k e)
  radius k e := u.radius (a.pick k e)
  dist := a.dist
  edge := a.edge
  second := a.second
  base := a.base

variable (a : Batch G u A d ρ ζ)
include a

theorem small_visit (p : Prepared S N α θ o) (cap : θ ≤ 1/100000) : a.visit.Small :=
  ⟨a.tiny_scale p cap,a.slope_lower p cap⟩

theorem valid (p : Prepared S N α θ o)  : a.visit.Valid := by
  refine ⟨p.unit,fun i => (le_add_of_nonneg_left (norm_nonneg _)).trans
    ((u.ord _).trans (a.left i)),?_,?_,fun i => (a.small_at_root p i).1,
    fun _ => a.allowed p (a.early _),fun _ _ => a.allowed p (a.later _ _),?_,
    fun x y => a.chord p x y,a.slope_upper p⟩
  · exact le_trans (by norm_num : (1:ℝ)/3 ≤ 1/2) (p.height _ (a.initial _).mem).1
  · change ‖S.W N a.root‖ ≤ 2*ρ*d
    exact (u.horizontal a.root).trans (by
      linarith only [a.center,(a.early a.base).2,mul_le_mul_of_nonneg_right a.le a.pd.le])
  · intro large k e
    change |S.Z N (a.pick k e)-S.Z N a.root| * d ≤ 5000*u.radius (a.pick k e)
    have core : u.core ≤ u.radius (a.pick k e) := by
      rw [← a.core]
      exact (le_mul_of_one_le_left A.core_pos.le large).trans
        ((A.near k).trans (a.dist k e).1)
    linarith only [a.heights p (a.early a.base) (a.later k e),a.inside a.base,core,u.pos]

end Batch

end Voronoi.Exponent.NearFoot
