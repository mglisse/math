import Voronoi.Schedules.Double
import Mathlib.Algebra.Group.Prod

/-!
# Starting a schedule and iterating the doubling step
-/

namespace Voronoi.Schedules

open Finset
open scoped Classical
noncomputable section


def initial (A : Type) [Fintype A] : Plan A (Fin 1) 1 where
  pos := by decide
  link _ _ := Equiv.refl _
  visit := dates 1 (fun _ _ => (0:ℕ))
  unique a b e := dates_inj a b e
  separate _ _ l j := by omega
  trees _ := by
    apply sparse_of_left
    intro u v w a b
    exact (dates_inj (by decide : 0 < 1) (by decide : 0 < 1)
      ((a.2.1.trans b.2.2).antisymm (b.2.1.trans a.2.2))).1

def growth (d : ℕ) : ℕ → ℕ
  | 0 => d
  | j+1 => growth d j * d ^ growth d j

theorem plans (A : Type) [Fintype A] [AddCommGroup A] (r : ℕ) :
    ∃ (F : Type) (_ : Fintype F) (_ : AddCommGroup F),
      Fintype.card A * Fintype.card F = growth (Fintype.card A) r ∧
        Nonempty (Plan A F (2^r)) := by
  induction r with
  | zero =>
    exact ⟨Fin 1,inferInstance,inferInstance,by simp [growth],⟨initial A⟩⟩
  | succ r ih =>
    obtain ⟨F,_,_,e,⟨p⟩⟩ := ih
    refine ⟨Next A F,inferInstance,inferInstance,?_,?_⟩
    · simp only [Next,Words,Fintype.card_prod,Fintype.card_fun,← mul_assoc,e,growth]
    · rw [Nat.pow_succ']
      exact ⟨p.double⟩

end
end Voronoi.Schedules
