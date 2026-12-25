import Voronoi.LocalRings.Layers

/-!
# Counting complete sets from the local annulus test
-/

namespace Voronoi.LocalRings

open Finset Timeline Endpoint Rounding Log Exponent.Spatial Orders.Space LocalGrid Exponent.Count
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
variable {f : Fork g A → Tag α ι × Tag α ι}
variable {U : Finset (α × α)} {q₀ j₀ : ℕ}

variable [Nonempty ι] [Fintype α] [Fintype ι]

variable {Z β : Type} [Fintype Z] {V : Bool → Z → β} {e : Z → Name α ι}
variable {G₀ : ℝ} {Y : Z → ℕ → ℕ} {u v : Z}

theorem paired (r : ℕ) (k0 : 1 ≤ K) (pack : Packing E (8*K+2) D)
    (o : 1 ≤ G₀) (pk : Packing E (8*(K*G₀)+2) m)
    (data : ∀ x, Function.Injective (p x))
    (cmp : Comparable p A K) (b0 : 0 < b) (test : Geometric p A (D*2) b C G₀)
    (size : Fintype.card α ≤ 2^h) (card : Fintype.card ι ≤ 2^h)
    {U : Finset (α × α)} (sub : ∀ e, (A e).Nonempty → e ∈ U)
    (small : Small A) (k2 : k ≤ 2)
    (M : Finset (Finset α)) (full : ∀ S ∈ M, S.card = k+2 ∧ ∃ t, Flow.Complete A S t) :
    M.card ≤ U.card * LocalCosts.cliqueCost D (Grid.required m b) r C (3*h) := by
  obtain ⟨g⟩ := grid data
  have t := Geometric.test k0 cmp o pk test g
  have n : g.levels.card ≤ 2^(3*h) := by
    refine g.levels_card.trans ((Nat.mul_le_mul size (Nat.mul_le_mul card card)).trans_eq ?_)
    rw [mul_comm 3, pow_mul]; ring
  exact LocalCosts.count_marks r k0 pack cmp (Grid.required_two m b0) t n
    (card.trans (Nat.pow_le_pow_right (by decide) (by omega))) sub small k2 M full

theorem paired_of_unique (r : ℕ) (k0 : 1 ≤ K) (pack : Packing (E × ℝ) (8*K+2) D)
    (o : 1 < G₀) (pk : Packing (E × ℝ) (8*(K*G₀)+2) m)
    (data : PairUnique p A)
    (cmp : Comparable p A K) (b0 : 0 < b) (test : Geometric p A (D*2) b C G₀)
    (size : Fintype.card α ≤ 2^h) (card : Fintype.card ι ≤ 2^h)
    {U : Finset (α × α)} (sub : ∀ e, (A e).Nonempty → e ∈ U)
    (small : Small A) (k2 : k ≤ 2)
    (M : Finset (Finset α)) (full : ∀ S ∈ M, S.card = k+2 ∧ ∃ t, Flow.Complete A S t) :
    M.card ≤ U.card * LocalCosts.cliqueCost D (Grid.required m b) r C (3*h) := by
  obtain ⟨t,inj,low⟩ := tiny_tag p
  refine paired r k0 pack o.le pk (fun _ _ _ e => inj (congrArg Prod.snd e)) (cmp.tag k0 t)
    b0 ?_ size card sub small k2 M full
  intro Z β _ e V R n c j w
  exact test _ _ e V R n c j fun z => (w z).forget o data low

end
end Voronoi.LocalRings
