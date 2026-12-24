import Voronoi.Tier.Input

/-!
# Summing finitely many bounds and admitting a fixed price expression
-/

namespace Voronoi.Tier

open Finset Towers Ledger
open scoped Classical
noncomputable section

variable {a b k n d i j m r s h t : ℕ} {f g x y z : ℕ → ℕ}
open Repetition (bits bits_large)
open Agreement (steps)
variable {μ : Basis}

theorem Rate.sum {α : Type} {v : α → ℕ → ℕ} (T : Finset α)
    (a : ∀ i ∈ T, Rate μ d (v i)) : Rate μ d (fun h => ∑ i ∈ T, v i h) := by
  induction T using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .const 0
  | @insert i T p ih =>
    simp only [sum_insert p]
    exact (a i (mem_insert_self ..)).add (ih fun _ m => a _ (mem_insert_of_mem m))

theorem Rate.app (a : Rate μ d f) (p : Agreement.Bound 0 g) :
    Rate μ d (fun h => g (f h)) := by
  obtain ⟨k,s⟩ := p.power_bound
  exact ((a.add (.const 2)).pow k).mono fun _ => s _

theorem Room.app (a : Room f) (p : Agreement.Bound 0 g) :
    Room (fun h => g (f h)) := by
  obtain ⟨k,s⟩ := p.power_bound
  exact ((a.add (.const 2)).power (.const k)).mono fun _ => s _

theorem Room.of_bound (a : Agreement.Bound 0 f) : Room f := Room.var.app a

end
end Voronoi.Tier
