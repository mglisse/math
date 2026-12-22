import Voronoi.Endpoint.Order

/-!
# The level at which two positions on a label coalesce
-/

namespace Voronoi.Endpoint

open Finset Timeline Rounding Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [Fintype ι] [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : α → ι → E}
variable {k n C D t s r u L : ℕ} {K : ℝ} {x y : α} {i j l : ι}

namespace Grid

variable (g : Grid p)


def time (x : α) : ι → ι := g.clock x

def center (x : α) (t : ℕ) (i : ι) := g.root.point t (p x i)

def rad := g.root.scale

omit [Fintype ι]

theorem pos (t : ℕ) : 0 < g.rad t := g.root.pos t

theorem grow : Monotone g.rad := g.root.grow

theorem double (t : ℕ) : g.rad (t+1) = 2*g.rad t := g.root.double t

theorem coarser (h : s ≤ t) (m : g.center x s i = g.center x s j) :
    g.center x t i = g.center x t j := g.root.coarser h m

theorem fine : g.center x 0 i = p x i := g.root.first _

theorem finest : g.center x 0 i = g.center x 0 j ↔ i = j := by
  rw [g.fine,g.fine,(g.distinct _).eq_iff]

theorem near (x : α) (t : ℕ) (i : ι) :
    dist (g.center x t i) (p x i) ≤ 2*g.rad t := g.root.near _ _ (g.mem _ _)

theorem diameter (h : g.center x t i = g.center x t j) :
    dist (p x i) (p x j) ≤ 4*g.rad t := by
  have a := g.near x t i
  rw [h] at a
  linarith only [a,g.near x t j,dist_triangle_left (p x i) (p x j) (g.center x t j)]

theorem together (x : α) (i j : ι) : ∃ t, g.center x t i = g.center x t j := by
  obtain ⟨t,h⟩ := g.root.root
  exact ⟨t,h _ (g.mem _ _) _ (g.mem _ _)⟩

def meet (x : α) (i j : ι) := Nat.find (g.together x i j)

theorem same (x : α) (i j : ι) :
    g.center x (g.meet x i j) i = g.center x (g.meet x i j) j :=
  Nat.find_spec (g.together x i j)

theorem le : g.meet x i j ≤ t ↔ g.center x t i = g.center x t j :=
  ⟨fun h => g.coarser h (g.same _ _ _), Nat.find_min' (g.together x i j)⟩

theorem triangle (x : α) (i j l : ι) :
    g.meet x i j ≤ max (g.meet x i l) (g.meet x l j) :=
  g.le.mpr ((g.le.mp (le_max_left _ _)).trans (g.le.mp (le_max_right _ _)))

theorem symm (x : α) (i j : ι) : g.meet x i j = g.meet x j i :=
  le_antisymm (g.le.mpr (g.same _ _ _).symm) (g.le.mpr (g.same _ _ _).symm)

theorem count (pack : Packing E K D) (A : Finset E) (z : E)
    (sub : ∀ a ∈ A, ∃ i, g.center x t i = a) (close : ∀ a ∈ A, dist a z ≤ K*g.rad t) :
    A.card ≤ D*2 := by
  refine g.root.local_count pack A z (t := t) ?_ close
  intro a ha
  obtain ⟨i,rfl⟩ := sub _ ha
  exact mem_image_of_mem _ (g.mem _ _)

end Grid

end
end Voronoi.Endpoint
