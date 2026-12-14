import Voronoi.Exposure.SidePositions

/-!
# Selecting the first exposed annulus and all later tests together
-/

namespace Voronoi.Exposure

open Finset Set Filter Exponent Exponent.Nearest Exponent.Count Exponent.Height Exponent.NearFoot
open scoped Classical Topology
noncomputable section

namespace Slice

variable {α θ η κ ζ δ ρ ξ D t ω τ ε K : ℝ} {d q n b l m H : ℕ}
variable {N X O P Q : R3} {f : Frame R3}

variable {S : Sample R3 (some d)} {u : Node S N} {G : TestGraph S q} {A : Annuli n κ}
variable {o W : Finset S.label} {Y : Layout S} {safe : Safety S}
variable {a : Batch G u A D (ρ/100) (ζ/100)}
variable {i : G.I} {j : G.J} {k l : Fin n} {e : G.edge}

structure Fits (a : Batch G u A D (ρ/100) (ζ/100)) (k : Fin n)
    (f : Frame R3) (ω : ℝ) (Y : Layout S) : Prop where
  low : 1/3 ≤ z N (query a Y k a.base)
  near : ‖h N (query a Y k a.base)‖ ≤ 2*ρ*D
  inside : ∀ e, ‖h N (query a Y k e)-u.O‖ ≤ 4*A.hi k
  small : ∀ i, Small N D ρ (Y.1 (G.i i)) (query a Y k a.base)
  large : ∀ j, Large N (a.scale j) ρ (Y.1 (G.j j)) (query a Y k a.base) (a.ref j)
  height : ∀ l e, k < l →
    |z N (query a Y l e)-z N (query a Y k a.base)| * D ≤ 5000*u.radius (a.pick l e)
  box : ∀ l e, InBox N u.O (query a Y k a.base) D ρ (query a Y l e)
  along : ∀ l e, Local.Along u.O f.T (h N (query a Y l e)) (u.radius (a.pick l e)) (ω/16)

theorem fit (a : Batch G u A D (ρ/100) (ζ/100)) (k : Fin n)
    (p : Prepared S N α θ o) (tiny : θ ≤ 1/100000) (large : 1 < κ) (pos : 0 < ω)
    (dir : ∀ l e, ‖u.ray (a.pick l e)-f.T‖ ≤ (ω/2)/16) :
    ∀ᶠ Y in 𝓝 (start S), Fits a k f ω Y := by
  filter_upwards [root a k p, eventually_all.mpr (fun i => near_small a k i p tiny),
    eventually_all.mpr (fun j => near_large a k j p),
    eventually_all.mpr (fun l => eventually_all.mpr fun e => heights a k l e p large),
    eventually_all.mpr (fun l => eventually_all.mpr fun e => box a k l e p),
    eventually_all.mpr (fun l => eventually_all.mpr fun e => along a l e pos (dir l e))]
      with Y z i j r b c
  exact ⟨z.1,z.2.1,z.2.2,i,j,r,b,c⟩

theorem single (large : 1 < κ) {r : ℝ}
    (i : r ∈ Icc (A.lo k) (A.hi k)) (j : r ∈ Icc (A.lo l) (A.hi l)) :
    k = l := by
  have cmp (k l) (u : r ∈ Icc (A.lo k) (A.hi k)) (v : r ∈ Icc (A.lo l) (A.hi l)) :
      ¬ k < l := fun t => (lt_mul_of_one_lt_left (A.hi_pos k) large).not_ge
        ((A.gaps t).trans (v.1.trans u.2))
  exact le_antisymm (not_lt.mp (cmp l k j i)) (not_lt.mp (cmp k l i j))

def Ready (a : Batch G u A D (ρ/100) (ζ/100)) (k : Fin n) :=
  ∀ e, Available S (a.pick k e) (G.x e) (G.y e) (labels G)

theorem pick (a : Batch G u A D (ρ/100) (ζ/100)) (large : 1 < κ)
    (many : m+loss d (cap q) ≤ n) :
    ∃ t : Fin m ↪o Fin n, ∀ k, Ready a (t k) := by
  let band (k : Fin n) (W) := u.radius W ∈ Icc (A.lo k) (A.hi k)
  have no : ∀ ⦃k l W⦄, band k W → band l W → k = l :=
    fun _ _ _ a b => single large a b
  refine suborder ((clear no (labels_size G)).imp ?_) many
  exact fun k g e => on_edge G e g (a.dist k e) (a.hit k e)

def node (Y : Layout S) (good : Good Y safe) (u : Node S N) (A : Annuli n κ) (k : Fin n) :
    Node good.sites N := ⟨u.O,u.flat,4*A.hi k,mul_pos (by norm_num) (A.hi_pos _)⟩

variable {ι : Fin (m+1) ↪o Fin n}

def visit (a : Batch G u A D (ρ/100) (ζ/100)) (b : Accuracy ξ ω τ ρ ζ)
    (pk : 0 < κ) (ι : Fin (m+1) ↪o Fin n) (good : Good Y safe)
    (v : Fits a (ι 0) f ω Y) :
    Visit (good.move G) (node Y good u A (ι 0)) (suffix A pk ι) D ρ ζ where
  pd := a.pd
  pos := b.pr
  tiny := b.small
  pz := b.pz
  core := rfl
  cap k := (a.cap (ι k.succ)).trans
    (mul_le_mul_of_nonneg_right (by linarith only [b.pz]) a.pd.le)
  scale := a.scale
  scale_min := a.scale_min
  ref := a.ref
  start := query a Y (ι 0)
  inside := v.inside
  pick k := query a Y (ι k.succ)
  radius k e := u.radius (a.pick (ι k.succ) e)
  dist k e := a.dist (ι k.succ) e
  edge := a.edge
  second := a.second
  base := a.base

end Slice

end
end Voronoi.Exposure
