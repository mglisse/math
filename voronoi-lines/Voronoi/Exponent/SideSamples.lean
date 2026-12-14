import Voronoi.Exponent.HeightStage

/-!
# Two sides at separated costs

All the first witnesses, and all the selected later witnesses, have
a common vertical bound. The labels forcing the height estimates
may be outside the bounded graph.
-/

namespace Voronoi.Exponent.NearFoot

open Set Finset Count Height Nearest Local
open scoped Classical

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {N X Y T O : E} {i j o : Finset S.label} {x y : S.label}
variable {α θ η κ ζ δ ρ ξ d t ω τ ε K : ℝ} {q n b l D : ℕ}
variable {u : Node S N} {G : TestGraph S q} {A : Annuli n κ}
variable {s : Scale E} {f g : Frame E}

structure Batch (G : TestGraph S q) (u : Node S N) (A : Annuli n κ)
    (d ρ ζ : ℝ) where
  pd : 0 < d
  pos : 0 < ρ
  tiny : ρ ≤ 1/1000000000000000
  pz : 0 < ζ
  small : 3000*ζ ≤ ρ
  core : A.core = u.core
  first : u.core ≤ ζ*d
  cap : ∀ k, A.hi k ≤ ζ*d
  left : ∀ i, u.cost (G.i i) ≤ ρ*d
  right : ∀ j, d ≤ u.cost (G.j j)
  exact : ∀ j, u.cost (G.j j) = size N (G.B j)
  start : G.edge → Finset S.label
  initial : ∀ e, S.Hit (start e) (G.x e) (G.y e)
  inside : ∀ e, u.radius (start e) ≤ u.core
  pick : Fin n → G.edge → Finset S.label
  hit : ∀ k e, S.Hit (pick k e) (G.x e) (G.y e)
  dist : ∀ k e, u.radius (pick k e) ∈ Icc (A.lo k) (A.hi k)
  edge : G.J → G.edge
  second : ∀ j, G.m (edge j) = j
  base : G.edge

namespace Batch

variable (a : Batch G u A d ρ ζ)
variable (p : Prepared S N α θ o)

abbrev root := a.start a.base
abbrev anchor (j : G.J) := a.start (a.edge j)
noncomputable def z0 := S.Z N a.root
noncomputable def scale (_a : Batch G u A d ρ ζ) (j : G.J) := u.cost (G.j j)
noncomputable def ref (j : G.J) := S.Q (a.anchor j) (G.j j)
noncomputable def L (j : G.J) := slope N (a.ref j)

def Window (X : E) := ‖h N X-u.O‖ ≤ ρ*d ∧ |z N X-a.z0| ≤ ρ

def Allowed (e : G.edge) (X : E) :=
  a.Window X ∧ Mixed.Win G.A G.B (G.l e) (G.m e) X

def Actual (_a : Batch G u A d ρ ζ) (i : Finset S.label) (e : G.edge) :=
  S.Hit i (G.x e) (G.y e) ∧ u.radius i ≤ ζ*d

include a

theorem le : ζ ≤ ρ := by linarith only [a.small,a.pz]

theorem loose : ρ ≤ 1/10000 := by linarith only [a.tiny]

theorem center : ‖u.O‖ ≤ ρ*d := (u.center _).trans (a.left (G.l a.base))

theorem early (e) : a.Actual (a.start e) e :=
  ⟨a.initial e,(a.inside e).trans a.first⟩

theorem later (k e) : a.Actual (a.pick k e) e :=
  ⟨a.hit k e,(a.dist k e).2.trans (a.cap k)⟩

theorem seen (x : G.I) : u.Seen (G.i x) := by
  obtain ⟨e,rfl⟩ := G.usedL x
  exact ⟨_,(a.initial e).mem,(a.initial e).left,a.inside e⟩

theorem marked (j) : a.anchor j ∈ S.M ∧ G.j j ∈ a.anchor j := by
  have t := (a.initial (a.edge j)).right
  rw [TestGraph.y,a.second] at t
  exact ⟨(a.initial _).mem,t⟩

theorem seen_right (j : G.J) : u.Seen (G.j j) :=
  ⟨_,(a.marked j).1,(a.marked j).2,a.inside _⟩

theorem scale_pos (j) : 0 < a.scale j := a.pd.trans_le (a.right _)

include p

theorem max_scale (j) : a.scale j ≤ 8*θ := by
  rw [scale,a.exact]
  exact (p.size_cap (a.marked j).1 (a.marked j).2).trans
    (mul_le_mul_of_nonneg_left (p.diam _ (a.marked j).1) (by norm_num))

theorem diam {e : G.edge} (h : a.Actual i e) : d/10 ≤ S.d i := by
  have cap := p.size_cap h.1.mem h.1.right
  have r := a.right (G.m e)
  rw [a.exact] at r
  change d ≤ size N (S.L (G.y e)) at r
  linarith only [r,cap,a.pd]

theorem short {e : G.edge} (h : a.Actual i e) :
    ∃ x ∈ i, ‖S.Q i x‖ ≤ d/10 ∧ z N (S.Q i x) ≤ (d/10)^2/100 := by
  obtain ⟨l,r⟩ := p.cost_foot (a.seen (G.l e)) h.1.mem (a.left _)
    (h.2.trans (mul_le_mul_of_nonneg_right a.le a.pd.le))
  have m := mul_le_mul_of_nonneg_right a.loose a.pd.le
  refine ⟨G.x e,h.1.left,by linarith only [l,m,a.pd],?_⟩
  linarith only [(abs_le.mp r).2,pow_le_pow_left₀ (mul_pos a.pos a.pd).le m 2,sq_nonneg d]

theorem heights {e k : G.edge} (h : a.Actual i e) (v : a.Actual j k) :
    |S.Z N j-S.Z N i| * d ≤ 1500*(u.radius j+u.radius i) := by
  have w := p.spread h.1.mem v.1.mem (a.diam p h) (a.diam p v) (a.short p h) (a.short p v)
  linarith only [w,u.diff j i]

theorem window {e} (h : a.Actual i e) : a.Window (S.X i) := by
  refine ⟨h.2.trans (mul_le_mul_of_nonneg_right a.le a.pd.le),?_⟩
  change |S.Z N i-S.Z N a.root| ≤ _
  apply (mul_le_mul_iff_left₀ a.pd).mp
  have b := a.early a.base
  linarith only [a.heights p b h,h.2,b.2,mul_le_mul_of_nonneg_right a.small a.pd.le]

end Batch

namespace Batch
variable {S : Sample E} {u : Node S N} {G : TestGraph S q} {o : Finset S.label}
variable (a : Batch G u A d ρ ζ) (p : Prepared S N α θ o)
include a p
variable {i : Finset S.label}

theorem allowed {e} (h : a.Actual i e) : a.Allowed e (S.X i) :=
  ⟨a.window p h,G.wins h.1⟩

end Batch
end Voronoi.Exponent.NearFoot
