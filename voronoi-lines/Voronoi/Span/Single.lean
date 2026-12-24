import Voronoi.Span.Travel
import Voronoi.Needle.Prices

/-!
# Charging a single band to the three pairs
-/

namespace Voronoi.Span

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {N O Z X Y U : R3} {c δ ε η J L R K T D : ℝ}
variable {b n m q k h : ℕ} {P : Angles χ} {f g x y : ℕ → ℕ} {V : ℕ → Motion χ}
open Tier
attribute [local instance] Exposure.geometry
open Breadth Travel Transverse ContactOrder
open Paths ShortPairs Powers Tickets Needle
variable {M : ℝ}

theorem single : ∃ f : ℕ → ℕ, Rate μ 2 f ∧
    ∀ {S : Sample R3 χ} {a n K R}, Roles S a n K R →
      R.Local S.M (Guard.band S) (f (levels S.n)) := by
  obtain ⟨f,s,y⟩ := Crown.marks (μ:=μ) χ
  refine ⟨f,s,?_⟩
  intro S a n K R v I j same
  rcases I.eq_empty_or_nonempty with z|⟨i,m⟩
  · simp [z]
  have p : 0 < (2:ℝ)^(Guard.band S i) := by positivity
  have u : ContactOrder.band ((S.within I j).scaled p) := by
    intro k b
    have w := Dyadic.band (S.positive_r _ (j b)) (same k b i m)
    rw [Sample.scaled_r]
    exact ⟨(one_le_div p).mpr w.1,(div_le_iff₀ p).mpr w.2⟩
  exact (y _ u).trans (Nat.mul_le_mul_right _ (v.support_le j))

end
end Voronoi.Span
