import Voronoi.Span.Single

/-!
# Charging a common travel length to the three pairs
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

theorem travel (pk : 1 ≤ M) :
    ∃ f : ℕ → ℕ, Rate μ 2 f ∧ ∀ {S : Sample R3 χ} {a t n K R},
      Roles S a n K R → Measurements S a t →
      ∀ I, I ⊆ S.M → ∀ T : ℝ, (∀ i ∈ I, S.d i ≤ M*T ∧ T ≤ t i) →
        I.card ≤ R.width I * f (levels S.n) := by
  obtain ⟨f,b,h⟩ := between_count (μ:=μ) pk
  refine ⟨f,b,?_⟩
  intro S a t n K R v g I j T u
  rcases I.eq_empty_or_nonempty with z|⟨i,m⟩
  · simp [z]
  have p : 0 < T := pos_of_mul_pos_right ((S.positive_d _ (j m)).trans_le
    (u i m).1) (zero_le_one.trans pk)
  have z : (Travel.between M).applies (S.within I j) := by
    refine ⟨S.d,fun i => a i*S.d i,?_,T,p,?_⟩
    · intro l b
      obtain ⟨⟨x,h,y,t,w⟩,s⟩ := g.band l (j b)
      rw [one_mul] at w
      exact ⟨rfl,⟨x,h,y,t,w⟩,s⟩
    intro l b
    refine ⟨(u l b).1,?_⟩
    have d := S.positive_d _ (j b)
    have e := mul_le_mul_of_nonneg_right (u l b).2 (g.pa _ (j b)).le
    rw [← g.size l (j b)] at e
    rw [← mul_assoc,pow_two]
    exact mul_le_mul_of_nonneg_right e d.le
  exact (h _ z).trans (Nat.mul_le_mul_right _ (v.support_le j))

end
end Voronoi.Span
