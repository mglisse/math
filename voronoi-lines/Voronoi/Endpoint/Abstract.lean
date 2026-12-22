import Voronoi.Endpoint.Divide

/-!
# Paired orders with a different spatial origin at every vertex
-/

namespace Voronoi.Endpoint

open Finset Timeline Rounding Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : α → ι → E}
variable {k n C D t s r L : ℕ} {K : ℝ} {x y : α} {i j l : ι}
variable {g : Grid p} {a : Bool} {e : α × α}
variable {d h b m R : ℕ} {u v w y' : Fork g A} {F G : Plot (Fork g A)}
variable {S' T : Finset (Fork g A)} {z z' : Tag α ι × Tag α ι} {c : Tag α ι}
variable {H : Finset (Tag α ι × Tag α ι)}
open Exponent.Count
variable [Nonempty ι] {G₀ : ℝ} {M : Finset ℕ}

variable [Fintype α] [Fintype ι]

theorem Geometric.test (k : 1 ≤ K) (cmp : Comparable p A K) (o : 1 ≤ G₀)
    (pack : Packing E (8*(K*G₀)+2) D) (a : Geometric p A L b C G₀) (g : Grid p) :
    g.Test A L (Grid.required D b) C := by
  rintro H h ⟨x,m,w⟩
  rcases H.eq_empty_or_nonempty with rfl|e
  · intro p; simp
  obtain ⟨R,g1⟩ := g.groups k cmp o pack e x m w
  exact a _ h _ g1

/-- Two local orders for each pair. The ambient space needs only
the two displayed packing estimates. The dependence of the cost
on the height is controlled by Growth.cost. -/
theorem paired (k0 : 1 ≤ K) (pack : Packing E (8*K+2) D)
    (o : 1 ≤ G₀) (pk : Packing E (8*(K*G₀)+2) m)
    (data : ∀ x, Function.Injective (p x))
    (cmp : Comparable p A K) (b0 : 0 < b) (test : Geometric p A (D*2) b C G₀)
    (size : Fintype.card α ≤ 2^h) (card : Fintype.card ι ≤ 2^h)
    {U : Finset (α × α)} (sub : ∀ e, (A e).Nonempty → e ∈ U)
    (small : Small A) (k2 : k ≤ 2)
    (M : Finset (Finset α)) (full : ∀ S ∈ M, S.card = k+2 ∧ ∃ t, Flow.Complete A S t) :
    M.card ≤ U.card * Grid.cost D (Grid.required m b) C (3*h) := by
  obtain ⟨g⟩ := grid data
  have t := Geometric.test k0 cmp o pk test g
  have n : g.levels.card ≤ 2^(3*h) := by
    refine g.levels_card.trans ((Nat.mul_le_mul size (Nat.mul_le_mul card card)).trans_eq ?_)
    rw [mul_comm 3, pow_mul]; ring
  exact g.count_marks k0 pack cmp (Grid.required_two m b0) t n
    (card.trans (Nat.pow_le_pow_right (by decide) (by omega))) sub small k2 M full

end
end Voronoi.Endpoint
