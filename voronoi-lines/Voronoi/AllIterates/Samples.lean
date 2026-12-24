import Voronoi.Latch.Finish
import Voronoi.Needle.Tested
import Voronoi.Ranges.Logs

/-!
# Uniform triple costs at every smaller size
-/

namespace Voronoi.AllIterates

open Finset Exponent Exponent.Count Nearest Arbitrary Budget Repetition Agreement
open scoped Classical
noncomputable section

variable {r n j h k d : ℕ} {f g : ℕ → ℕ}

theorem majorant (a : Bound r f) :
    ∃ g, Bound r g ∧ ∀ h j, j ≤ h → f j ≤ g h := by
  obtain ⟨k,q⟩ := a.power_bound
  refine ⟨_,((Bound.step r).add (.const 2)).pow k,?_⟩
  intro h j c
  exact (q j).trans (Nat.pow_le_pow_left (Nat.add_le_add_right (Ranges.steps_mono r c) _) _)

theorem tested (r : ℕ) :
    ∃ g, Bound r g ∧ ∀ n, Shadow.TripleCost n (g (levels n)) := by
  obtain ⟨f,s,v⟩ := Latch.triples (some Germ.limit) r
  obtain ⟨g,b,h⟩ := majorant s
  exact ⟨_,(Bound.const 16).mul b,fun n =>
    Needle.tested_of_price (f:=f) v (h (levels n)) le_rfl⟩

end
end Voronoi.AllIterates
