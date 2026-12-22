import Voronoi.Endpoint.Outside

/-!
# A split specified by two possibly different reference events
-/

namespace Voronoi.Endpoint

open Finset Timeline Rounding Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : α → ι → E}
variable {k n C D t s r u L : ℕ} {K : ℝ} {x y : α} {i j l : ι}
variable {g : Grid p} {a : Bool} {e : α × α}
variable [Nonempty ι] {z w : Tag α ι × Tag α ι} {v : Fork g A} {T : Finset ℕ}

def labels (z : Tag α ι × Tag α ι) := (z.1.1,z.2.1)

omit [LinearOrder ι] [Nonempty ι] in
theorem side_label (z : Tag α ι × Tag α ι) (a : Bool) :
    side a (labels z) = (side a z).1 := by cases a <;> rfl

namespace Grid

variable (g : Grid p)

def track (z : Tag α ι × Tag α ι) (t : ℕ) (i : ι) :=
  ∀ a, g.center (side a (labels z)) t i =
    g.center (side a (labels z)) t (ref (side a z))

def mark (A : α × α → Finset ι) (z : Tag α ι × Tag α ι) (t : ℕ) :=
  0 < t ∧ ∃ i ∈ A (labels z), ∃ j ∈ A (labels z), g.track z t i ∧
    g.joint (labels z) i j = t

theorem tracks (a : g.track z s i) (h : s ≤ t) : g.track z t i :=
  fun k => g.coarser h (a k)

theorem together_at (a : g.track z t i) (b : g.track z t j) :
    g.duo (labels z) t i = g.duo (labels z) t j :=
  side_ext fun x => by rw [g.duo_side,g.duo_side,a x,b x]

theorem next_to (a : g.track z t i) (h : g.duo (labels z) t i = g.duo (labels z) t j) :
    g.track z t j := fun b => (g.project h b).symm.trans (a b)

theorem discard (m : g.mark A z t) (h : g.track z t i) :
    ∃ j ∈ A (labels z), g.track z t j ∧ g.joint (labels z) i j = t := by
  obtain ⟨_,j,a,l,b,c,q⟩ := m
  have y := g.together_at h c
  have u := g.joint_le.mp q.le
  by_cases n : g.joint (labels z) i j = t
  · exact ⟨j,a,c,n⟩
  refine ⟨l,b,g.next_to c u,le_antisymm (g.joint_le.mpr (y.trans u)) ?_⟩
  by_contra! p
  have d : g.joint (labels z) i j ≤ t-1 := by have := g.joint_le.mpr y; omega
  have r : g.joint (labels z) i l ≤ t-1 := by omega
  have := g.joint_le.mpr ((g.joint_le.mp d).symm.trans (g.joint_le.mp r))
  omega

omit [Nonempty ι] in
theorem separate (h : s < g.joint e i j) (q : s < g.joint e i l)
    (w : g.duo e s j = g.duo e s l) : g.joint e i j = g.joint e i l :=
  le_antisymm (g.joint_le.mpr ((g.joined e i l).trans (g.above q.le w.symm)))
    (g.joint_le.mpr ((g.joined e i j).trans (g.above h.le w)))

theorem at_fork {v : Fork g A} (l : v.edge = labels z) (m : g.track z v.level v.key) :
    g.mark A z v.level := by
  obtain ⟨j,b,t⟩ := v.divides
  exact ⟨v.pos,_,l ▸ v.chosen,j,l ▸ b,m,l ▸ t⟩

end Grid

end
end Voronoi.Endpoint
