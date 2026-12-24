import Voronoi.Recursive.Prices

/-!
# Uniform estimates in the length of the list

The constant depends on b and r. The coefficient D of the common-edge
test appears only once and multiplies only the event term.
-/

namespace Voronoi.Recursive

open Finset Timeline Endpoint Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {P : α → Finset ι}
variable {k n C D t s r L d h b m R : ℕ} {x y : α} {i j l : ι}
variable {a : Bool} {e : α × α} {U : Finset (α × α)}
variable {z z' : Tag α ι × Tag α ι} {c : Tag α ι}
variable {H : Finset (Tag α ι × Tag α ι)}
variable {E : Type} [MetricSpace E] {p : α → ι → E} {g : Grid p}
variable {K : ℝ} {M : Finset ℕ} {u j₀ : ℕ}

open Agreement

/-- Repetition with an arbitrary fixed number of binary logarithms. -/
theorem repetition (b r : ℕ) :
    ∃ C : ℕ, ∀ m : ℕ, Estimate b m (C*(steps r m+1)) (C*(steps r m+1)) := by
  obtain ⟨C,c⟩ := linear_bound (price r b).later
  exact ⟨C,fun m => (Short.valid b _).larger (Repetition.bits_large m).le (c m) (c m)⟩

/-- The spatial version can use the same height bound for its two
lists, since iteration has already been proved for ordinary timelines. -/
theorem spatial_price (D b r : ℕ) :
    Bound r (fun h => factor D b (r+1) h h) :=
  factor_bound D (f:=fun h => h) Bound.var (price r b)

theorem spatial (D b r : ℕ) :
    ∃ L, ∀ ⦃α ι E : Type⦄ [Fintype α] [LinearOrder ι] [Fintype ι] [Nonempty ι]
      [MetricSpace E] {p : α → ι → E} {g : Grid p} {K : ℝ} {C h : ℕ}
      {A : α × α → Finset ι} {P : α → Finset ι} {U : Finset (α × α)},
      1 ≤ K → Packing E (8*K+2) D → Comparable p A K → g.Due A P →
      2 ≤ b → g.Test A (D*2) b C → g.levels.card ≤ 2^h → Fintype.card ι ≤ 2^h →
      (∀ e, (A e).Nonempty → e ∈ U) →
      mass univ A ≤ L*(steps r h+1)*(U.card+C*weight P) := by
  obtain ⟨L,c⟩ := linear_bound (spatial_price D b (r+1))
  refine ⟨L,?_⟩
  intro α ι E _ _ _ _ _ p g K C h A P U one pack cmp due b2 test size card sub
  exact (occurrence_count one pack cmp due b2 test size card sub (r+2)).trans
    (Nat.mul_le_mul_right _ (c h))

end
end Voronoi.Recursive
