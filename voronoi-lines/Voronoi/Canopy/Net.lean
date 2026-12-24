import Voronoi.SpatialTree.Walks
import Voronoi.Ticks.Arithmetic

/-!
# Reading cells at integer levels on a finite tree
-/

namespace Voronoi.Canopy

open Finset SpatialTree Exponent Exponent.Count Exponent.Spatial
open scoped Classical
noncomputable section

variable {E ι : Type} [MetricSpace E] {S : Finset E} {x y z : E}
variable {a b i j k l : ℤ} {D B h n m t u : ℕ} {K : ℝ}

/-- The extra datum beyond a levels tree is the location of its
bottom scale on the absolute logarithmic axis. -/
structure Net (E : Type) [MetricSpace E] where
  S : Finset E
  used : S.Nonempty
  f : Levels S
  bot : ℤ
  scale : ∀ t : ℕ, f.scale t = Ticks.pow16 (bot+t)

namespace Net

variable (g : Net E)
abbrev Cell := Node g.f
def top := g.bot + (g.f.top : ℤ)
def height (i : ℤ) := min (i-g.bot).toNat g.f.top
def Within (i : ℤ) := g.bot ≤ i ∧ i ≤ g.top

def entry (x : E) : E := if x ∈ g.S then x else g.used.choose
theorem included (x : E) : g.entry x ∈ g.S := by
  by_cases a : x ∈ g.S
  · simpa only [entry,if_pos a] using a
  simpa only [entry,if_neg a] using g.used.choose_spec

def leaf (x : E) : g.Cell := g.f.node (g.included x) (Nat.zero_le _)
def cell (x : E) (i : ℤ) : g.Cell := g.f.node (g.included x) (min_le_right (i-g.bot).toNat _)
instance : Nonempty g.Cell := ⟨g.leaf g.used.choose⟩

theorem center (m : x ∈ g.S) : (g.leaf x).center = x := by
  change g.f.point 0 (g.entry x) = _
  rw [g.f.first,entry,if_pos m]

theorem point (m : x ∈ g.S) (i : ℤ) : (g.cell x i).center = g.f.point (g.height i) x := by
  change g.f.point (g.height i) (g.entry x) = _
  rw [entry,if_pos m]

theorem contains (x : E) (i : ℤ) : g.cell x i ≤ g.leaf x :=
  Node.subtree _ _ (Nat.zero_le _) _

theorem nested (x : E) (l : i ≤ j) : g.cell x j ≤ g.cell x i :=
  Node.subtree _ _ (min_le_min_right _ (Int.toNat_le_toNat (by omega))) _

theorem location (v : g.Within i) : g.bot + (g.height i : ℤ) = i := by
  unfold Within top at v
  unfold height
  omega

theorem level (v : g.Within i) (x : E) : (g.cell x i).radius = Ticks.pow16 i := by
  change g.f.scale (g.height i) = _
  rw [g.scale,g.location v]

theorem bottom (x : E) : (g.leaf x).radius = Ticks.pow16 g.bot := by
  change g.f.scale 0 = _
  rw [g.scale]
  simp

theorem above {A : g.Cell} (v : A ≤ g.leaf x) (m : x ∈ g.S) :
    dist A.center x ≤ 2*A.radius := by
  simpa only [g.center m] using Node.close v

theorem near (m : x ∈ g.S) (v : g.Within i) :
    dist (g.cell x i).center x ≤ 2*Ticks.pow16 i := by
  simpa only [g.level v x] using g.above (g.contains x i) m

theorem inside {A : g.Cell} (v : A ≤ g.leaf x) (m : x ∈ g.S) (w : A ≤ g.leaf y)
    (n : y ∈ g.S) : dist x y ≤ 4*A.radius := by
  linarith only [g.above v m,g.above w n,dist_triangle_left x y A.center]

theorem same {A : g.Cell} (m : g.cell x i ≤ A) (v : g.Within i) :
    A.radius ≤ Ticks.pow16 i := (g.f.grow (Node.higher m)).trans_eq (g.level v x)

end Net

end
end Voronoi.Canopy
