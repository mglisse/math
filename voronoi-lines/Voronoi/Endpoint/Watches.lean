import Voronoi.Endpoint.LightGaps

/-!
# One repetition bound accounts for all changes on one side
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

namespace Fork

variable [Nonempty ι] [Fintype α] [Fintype ι]

def watch (g : Grid p) (P : α → Finset ι) (d : ℕ) (z : Tag α ι) :=
  g.branches P z ∪ g.light P d z

theorem watch_valid (g : Grid p) (P : α → Finset ι) (d : ℕ) :
    Valid (watch g P d) g.levels := fun v =>
  union_subset (g.branches_valid P v) (g.light_valid P d v)

theorem watch_cost (g : Grid p) (P : α → Finset ι)
    (b : Fintype.card ι ≤ 2^h) (u : h ≤ 2^d) :
    weight (watch g P d) ≤ (2+2*(d+1))*weight P := by
  apply le_trans (sum_le_sum (s := univ) fun z _ =>
    card_union_le (g.branches P z) (g.light P d z))
  rw [sum_add_distrib]
  exact (Nat.add_le_add (g.branches_cost P) (g.light_cost P b u)).trans_eq (by ring)

namespace Route

variable (J : Route F)

theorem packets (k : 1 ≤ K) (pack : Packing E (8*K+2) D) (cmp : Comparable p A K)
    (q : g.Due A P) (s : Stable F P d) (f : F.Uniform (grade P a)) :
    fewInGap (J.prior P) (J.dest P) level (watch g P d) (pair P) (D*2+3) := by
  intro T m z e i h
  by_cases r : i = a
  · subst i
    refine card_image_le.trans (one_chain (z := z) (a := a) k pack cmp q ?_ ?_ ?_)
    · intro u y
      rw [← e _ y]
      exact J.seen q ((J.before P).mp (m y)).1
    · intro u y
      rw [← e _ y]
      exact J.pinned q f ((J.before P).mp (m y)).1
    · exact fun _ w _ v => (h _ w _ v).sub subset_union_left
  · have eq : i = !a := by cases i <;> cases a <;> simp_all
    subst i
    exact (J.other q s f m e (fun _ w _ v => (h _ w _ v).sub subset_union_right)).trans (by omega)

def price (D b C d h : ℕ) :=
  (Short.price b h + Short.price b h*C*(2+2*(d+1)))*((D*2+3)+(D*2+3))

include J in
theorem images (k : 1 ≤ K) (pack : Packing E (8*K+2) D) (cmp : Comparable p A K)
    (q : g.Due A P) (p : 2 ≤ b) (test : g.Test A (D*2) b C)
    (size : g.levels.card ≤ 2^h) (card : Fintype.card ι ≤ 2^h) (big : h ≤ 2^d)
    (s : Stable F P d) (f : F.Uniform (grade P a)) (r : F.Paths) :
    (F.nodes.image (pair P)).card ≤ F.roots.card + price D b C d h*(F.roots.card + weight P) := by
  have v := count_image (J.packets k pack cmp q s f) (fun u _ => u.mem_levels)
    size (watch_valid g P d) (J.cost_test k pack cmp q r p test)
  refine (J.cover P).trans (Nat.add_le_add_left (v.trans ?_) _)
  conv_rhs => rw [price,mul_right_comm]
  apply Nat.mul_le_mul_right
  conv_rhs => rw [add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ ((J.few P).trans (Nat.le_add_right ..)))
    (by
      rw [mul_assoc (Short.price b h*C)]
      exact Nat.mul_le_mul_left _ ((watch_cost g P card big).trans (Nat.mul_le_mul_left _ (Nat.le_add_left ..))))

end Route

end Fork

end
end Voronoi.Endpoint
