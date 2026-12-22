import Voronoi.Endpoint.Board
import Voronoi.Endpoint.Combine

/-!
# A nested partition of the occurrences of each pair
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

def side {β : Type} (a : Bool) (e : β × β) := if a then e.2 else e.1

theorem side_ext {β : Type} {v w : β × β} (h : ∀ a, side a v = side a w) : v = w :=
  Prod.ext (h false) (h true)

theorem side_pair {β : Type} (f : Bool → β) (a : Bool) :
    side a (f false,f true) = f a := by cases a <;> rfl

theorem opp {β : Type} (v : β × β) (a : Bool) :
    (side a v,side (!a) v) = v ∨ (side a v,side (!a) v) = v.swap := by
  cases a <;> simp [side,Prod.swap]

namespace Grid

variable (g : Grid p)

def duo (e : α × α) (t : ℕ) (i : ι) := (g.center e.1 t i,g.center e.2 t i)

def joint (e : α × α) (i j : ι) := max (g.meet e.1 i j) (g.meet e.2 i j)

theorem duo_side (e : α × α) (t : ℕ) (i : ι) (a : Bool) :
    side a (g.duo e t i) = g.center (side a e) t i := by cases a <;> rfl

theorem project (h : g.duo e t i = g.duo e t j) (a : Bool) :
    g.center (side a e) t i = g.center (side a e) t j := by
  rw [← g.duo_side,← g.duo_side,h]

theorem joint_le : g.joint e i j ≤ t ↔ g.duo e t i = g.duo e t j := by
  simp only [joint,max_le_iff,g.le,duo,Prod.mk.injEq]

theorem joint_pos (d : i ≠ j) (e : α × α) : 0 < g.joint e i j := by
  by_contra! h
  exact d (g.finest.mp (g.project (g.joint_le.mp h) false))

theorem above (a : s ≤ t) (h : g.duo e s i = g.duo e s j) :
    g.duo e t i = g.duo e t j := g.joint_le.mp ((g.joint_le.mpr h).trans a)

theorem joined (e : α × α) (i j : ι) :
    g.duo e (g.joint e i j) i = g.duo e (g.joint e i j) j :=
  g.joint_le.mp le_rfl

def levels [Fintype α] [Fintype ι] :=
  (univ : Finset (α × ι × ι)).image fun t => g.meet t.1 t.2.1 t.2.2

section

variable [Fintype α] [Fintype ι]

theorem meet_mem (x : α) (i j : ι) : g.meet x i j ∈ g.levels :=
  mem_image.mpr ⟨(x,i,j),mem_univ _,rfl⟩

theorem joint_mem (e : α × α) (i j : ι) : g.joint e i j ∈ g.levels := by
  rcases le_total (g.meet e.1 i j) (g.meet e.2 i j) with l | l
  · rw [joint,max_eq_right l]; exact g.meet_mem _ _ _
  · rw [joint,max_eq_left l]; exact g.meet_mem _ _ _

theorem levels_card :
    g.levels.card ≤ Fintype.card α * (Fintype.card ι * Fintype.card ι) :=
  card_image_le.trans_eq (by simp)

end

end Grid

end
end Voronoi.Endpoint
