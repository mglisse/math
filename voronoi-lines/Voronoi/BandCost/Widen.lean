import Voronoi.BandCost.Layers

/-!
# Extending a dyadic test to a bounded ratio
-/

namespace Voronoi.BandCost

open Finset Exponent Exponent.Count Exponent.Nearest Tier
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {α : Type}
variable {μ : Basis} {n m k j : ℕ} {R K H D : ℝ} {a f g : ℕ → ℕ}
variable {Q U W : Sample R3 χ → Prop}

/-- A bounded ratio of scales uses a bounded number of dyadic classes.
The selecting function need not be unchanged by taking subfamilies. -/
theorem widen (p : Guard.Bound W (Rate μ k)) (R : ℝ)
    (plan : ∀ S, Q S → ∃ f : Finset S.label → ℝ,
      (∀ i ∈ S.M, 0 < f i) ∧ (∀ i ∈ S.M, ∀ j ∈ S.M, f j ≤ R*f i) ∧
      ∀ I (b : I ⊆ S.M), OneBand I f → W (S.within I b)) :
    Guard.Bound Q (Rate μ k) := by
  obtain ⟨m,u⟩ := pow_unbounded_of_one_lt R (by norm_num : (1:ℝ) < 2)
  refine layers p (Rate.const (m+1)) ?_
  intro S h
  obtain ⟨f,v,r,l⟩ := plan S h
  let c := Dyadic.color m ∘ f
  refine ⟨Fin (m+1),c,(card_le_univ _).trans (by simp),?_⟩
  intro i a
  have sub : (S.piece c i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  refine l _ sub ⟨(2:ℝ)^Dyadic.idx (f i),by positivity,?_⟩
  intro j b
  have t := sub b
  have e : c j = c i := (mem_fiber.mp b).2
  apply Dyadic.band (v _ t)
  exact le_antisymm
    (le_of_not_gt fun g => (r _ a _ t).not_gt (Dyadic.gap u.le (v _ a) (v _ t) e.symm g))
    (le_of_not_gt fun g => (r _ t _ a).not_gt (Dyadic.gap u.le (v _ t) (v _ a) e g))

end
end Voronoi.BandCost
