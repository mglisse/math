import Voronoi.Recursive.Cliques
import Voronoi.Endpoint.Unique

/-!
# Annular tests with local references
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

open Rounding Exponent.Count
variable [Fintype α] [Fintype ι] [Nonempty ι] {G₀ : ℝ}

theorem paired (r : ℕ) (k0 : 1 ≤ K) (pack : Packing E (8*K+2) D)
    (o : 1 ≤ G₀) (pk : Packing E (8*(K*G₀)+2) m)
    (data : ∀ x, Function.Injective (p x))
    (cmp : Comparable p A K) (b0 : 0 < b) (test : Geometric p A (D*2) b C G₀)
    (size : Fintype.card α ≤ 2^h) (card : Fintype.card ι ≤ 2^h)
    {U : Finset (α × α)} (sub : ∀ e, (A e).Nonempty → e ∈ U)
    (small : Small A) (k2 : k ≤ 2)
    (M : Finset (Finset α)) (full : ∀ S ∈ M, S.card = k+2 ∧ ∃ t, Flow.Complete A S t) :
    M.card ≤ U.card * cliqueCost D (Grid.required m b) r C (3*h) := by
  obtain ⟨g⟩ := grid data
  have t := Geometric.test k0 cmp o pk test g
  have n : g.levels.card ≤ 2^(3*h) := by
    refine g.levels_card.trans ((Nat.mul_le_mul size (Nat.mul_le_mul card card)).trans_eq ?_)
    rw [mul_comm 3, pow_mul]; ring
  exact count_marks r k0 pack cmp (Grid.required_two m b0) t n
    (card.trans (Nat.pow_le_pow_right (by decide) (by omega))) sub small k2 M full

theorem paired_of_unique (r : ℕ) (k0 : 1 ≤ K) (pack : Packing (E × ℝ) (8*K+2) D)
    (o : 1 < G₀) (pk : Packing (E × ℝ) (8*(K*G₀)+2) m)
    (data : PairUnique p A)
    (cmp : Comparable p A K) (b0 : 0 < b) (test : Geometric p A (D*2) b C G₀)
    (size : Fintype.card α ≤ 2^h) (card : Fintype.card ι ≤ 2^h)
    {U : Finset (α × α)} (sub : ∀ e, (A e).Nonempty → e ∈ U)
    (small : Small A) (k2 : k ≤ 2)
    (M : Finset (Finset α)) (full : ∀ S ∈ M, S.card = k+2 ∧ ∃ t, Flow.Complete A S t) :
    M.card ≤ U.card * cliqueCost D (Grid.required m b) r C (3*h) := by
  obtain ⟨t,inj,low⟩ := tiny_tag p
  refine paired r k0 pack o.le pk (fun _ _ _ e => inj (congrArg Prod.snd e)) (cmp.tag k0 t)
    b0 ?_ size card sub small k2 M full
  exact fun H h R w => test H h R fun z m => (w z m).forget o data low

end
end Voronoi.Recursive
