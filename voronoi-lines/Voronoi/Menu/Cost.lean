import Voronoi.Menu.Event

/-!
# Total storage and the sum of list prices
-/

namespace Voronoi.Menu

open Finset Timeline Rounding
open scoped Classical
noncomputable section

variable {α β κ ι : Type} {n m k b r C D M L : ℕ}
variable {v : β → α} {x : α} {e : β} {i j t : ι} {z : κ}

variable [Fintype ι] [LinearOrder ι]
variable {ask : Atom κ β ι → Atom κ β ι → Prop}
variable {P : α → Finset ι} {A : β → Finset ι} {R : Finset κ}

variable [Fintype β]
variable {w : α → ι → ℝ}

variable [Fintype α]

/-- The finite combinatorial task, for every placement of the events. -/
def Contract (v : β → α) (ask : Atom κ β ι → Atom κ β ι → Prop) (M D : ℕ) :=
  ∀ P, ∃ R A, Suitable v ask R A P ∧ Light v A P ∧ R.card + weight A ≤ D * (M + weight P)

def Plans.cost (J : Plans v ask) (w : α → ι → ℝ) :=
  ∑ x, ∑ t, w x t * J.load x t

theorem Plans.billed (J : Plans v ask) (pos : ∀ x t, 0 ≤ w x t)
    (pr : J.marks = Tags w) (h : Light v J.tickets (Tags w)) :
    J.cost w ≤ (J.total : ℝ) + 2 * weightOf w := by
  have p := sum_le_sum (s:=univ) fun x _ => J.charged pos pr h x
  have eq : ∑ x, ∑ e ∈ rows v x, ((J.tickets e).card : ℝ) = weight J.tickets := by
    rw [weight,Nat.cast_sum]
    exact sum_fiberwise _ _ _
  rw [sum_add_distrib,eq,← mul_sum] at p
  apply p.trans
  rw [total,Nat.cast_add]
  exact add_le_add_left (le_add_of_nonneg_left (Nat.cast_nonneg _)) _

theorem priced (h : Contract v ask M D) (pos : ∀ x t, 0 ≤ w x t) :
    ∃ J : Plans v ask, J.total + J.cost w ≤
      2 * D * (M : ℝ) + (2 * D + 2) * weightOf w := by
  obtain ⟨R,A,z,a,b⟩ := h (Tags w)
  let J : Plans v ask := ⟨(R,A,Tags w),z⟩
  have x : (weight (Tags w) : ℝ) ≤ weightOf w := by
    rw [weight,Nat.cast_sum]
    exact sum_le_sum fun x _ => events_size (pos x)
  have c : (J.total : ℝ) ≤ D * ((M : ℝ) + weightOf w) := by
    have e : J.total ≤ D * (M + weight (Tags w)) := b
    exact (Nat.cast_le (α:=ℝ)).mpr e |>.trans (by
      push_cast
      exact mul_le_mul_of_nonneg_left (add_le_add_right x _) (Nat.cast_nonneg _))
  exact ⟨J,by linarith only [c,J.billed pos rfl a]⟩

end
end Voronoi.Menu
