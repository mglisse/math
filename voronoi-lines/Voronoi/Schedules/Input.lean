import Voronoi.Schedules.Graph
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex

/-!
# Inspecting a cover of a complete bipartite graph
-/

namespace Voronoi.Schedules

open Finset
open scoped Classical
noncomputable section

variable {A F : Type} {m i j t : ℕ}

/-- For each pair of types a permutation matches the copies of one type
with the copies of the other. The right endpoint is the input. -/
def mates (c : A → A → Equiv.Perm F) (u v : A × F) : Prop :=
  c u.1 v.1 v.2 = u.2

def present (f : A × F → ℕ → ℕ) (m t : ℕ) (v : A × F) : Prop :=
  f v 0 ≤ t ∧ t ≤ f v (m-1)

structure Plan (A F : Type) (m : ℕ) where
  pos : 0 < m
  link : A → A → Equiv.Perm F
  visit : A × F → ℕ → ℕ
  unique : ∀ {v w i j}, i < m → j < m → visit v i = visit w j → v = w ∧ i = j
  separate : ∀ {u v w i j}, mates link u v → mates link u w → i < j → j < m →
    visit v i < visit w j
  trees : ∀ t, Forest fun u v => mates link u v ∧ present visit m t v

namespace Plan

variable (p : Plan A F m)

def first (v : A × F) := p.visit v 0

def last (v : A × F) := p.visit v (m-1)

theorem last_inj : Function.Injective p.last :=
  fun _ _ e => (p.unique (by have := p.pos; omega : m-1 < m)
    (by have := p.pos; omega : m-1 < m) e).1

theorem before_last (v : A × F) (h : i < m) : p.visit v i ≤ p.last v := by
  rcases eq_or_lt_of_le (show i ≤ m-1 by omega) with rfl|b
  · exact le_rfl
  · have l : mates p.link (v.1,p.link v.1 v.1 v.2) v := rfl
    exact (p.separate l l b (by omega)).le

theorem first_le (v : A × F) : p.first v ≤ p.last v := p.before_last v p.pos

end Plan

end
end Voronoi.Schedules
