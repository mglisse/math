import Voronoi.Guard.Count
import Voronoi.Tier.Calendar

/-!
# Finite partitions at any exponential level
-/

namespace Voronoi.BandCost

open Finset Exponent Exponent.Count Exponent.Nearest Tier
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {α : Type}
variable {μ : Basis} {n m k j : ℕ} {R K H D : ℝ} {a f g : ℕ → ℕ}
variable {Q U W : Sample R3 χ → Prop}

/-- Only closure under products and sums is needed for these partitions. -/
theorem layers (p : Guard.Bound W (Rate μ k)) (u : Rate μ k a)
    (plan : ∀ S, Q S → ∃ (β : Type) (z : Finset S.label → β),
      (S.M.image z).card ≤ a (Budget.levels S.n) ∧ ∀ i ∈ S.M, W (S.piece z i)) :
    Guard.Bound Q (Rate μ k) := by
  obtain ⟨f,r,h⟩ := p
  exact ⟨_,u.mul r,Guard.Pays.layers (W:=W) (f:=f) h a plan⟩

theorem pair (p : Guard.Bound W (Rate μ k)) (q : Guard.Bound U (Rate μ k))
    (plan : ∀ S, Q S → ∃ z : Finset S.label → Bool, ∀ i ∈ S.M, W (S.piece z i) ∨ U (S.piece z i)) :
    Guard.Bound Q (Rate μ k) := by
  obtain ⟨f,r,h⟩ := p
  obtain ⟨g,s,y⟩ := q
  have v : Guard.Pays (fun S => W S ∨ U S) (fun n => f n+g n) := Guard.Pays.either h y
  refine layers (W:=fun S => W S ∨ U S) ⟨_,r.add s,v⟩ (Rate.const 2) ?_
  intro S u
  obtain ⟨z,l⟩ := plan S u
  exact ⟨Bool,z,(card_le_univ _).trans (by decide),l⟩

end
end Voronoi.BandCost
