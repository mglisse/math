import Voronoi.Once.Bound
import Voronoi.Guard.Count

/-!
# Counting a partition while using the original grouping only once
-/

namespace Voronoi.Guard

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {r : ℕ} {Q R U : Sample R3 χ → Prop}

theorem Bound.classical_once (a : Bound Q (Once.Cost 1)) : Bound Q := by
  obtain ⟨f,s,h⟩ := a
  exact ⟨f,s.small,h⟩

/-- The return from a single family only uses constant multiples
and sums. The two forms of the estimate differ in the price for
the last family. -/
class Tally (r : outParam ℕ) (Λ : (ℕ → ℕ) → Prop) : Prop where
  basic : ∀ {f}, Agreement.Bound r f → Λ f
  plus : ∀ {f g}, Λ f → Λ g → Λ (fun h => f h + g h)
  times : ∀ {f}, Λ f → ∀ k : ℕ, Λ (fun h => k * f h)

instance (r : ℕ) : Tally r (Once.Cost r) :=
  ⟨Once.Cost.basic,Once.Cost.add,Once.Cost.scale⟩

instance (r : ℕ) : Tally r (Agreement.Bound r) :=
  ⟨id,Agreement.Bound.add,fun s k => (Agreement.Bound.const k).mul s⟩

variable {Λ : (ℕ → ℕ) → Prop} [Tally r Λ]

include r in
theorem Bound.fixed (a : Bound R Λ) (k : ℕ)
    (plan : ∀ S, Q S → ∃ (β : Type) (z : Finset S.label → β),
      (S.M.image z).card ≤ k ∧ ∀ i ∈ S.M, R (S.piece z i)) : Bound Q Λ := by
  obtain ⟨f,s,h⟩ := a
  exact ⟨_,Tally.times s k,Pays.layers (f:=f) h (fun _ => k) plan⟩

theorem Bound.join (a : Bound R (Agreement.Bound r)) (b : Bound U Λ) :
    Bound (fun S => R S ∨ U S) Λ := by
  obtain ⟨f,s,h⟩ := a
  obtain ⟨g,t,v⟩ := b
  exact ⟨_,Tally.plus (Tally.basic (Λ:=Λ) s) t,Pays.either (f:=f) (g:=g) h v⟩

end
end Voronoi.Guard
