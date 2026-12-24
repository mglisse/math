import Voronoi.Recursive.Colours

/-!
# A repetition estimate along a path with one fixed label

The coefficient C from the graph test multiplies the event budget only.
The number of depth levels and the size of the original time set use
different parameters.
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
variable {K : ℝ} {M : Finset ℕ} {q₀ j₀ : ℕ}

open Agreement
open Fork
variable {u v w y' : Fork g A} {F G : Plot (Fork g A)}
variable {S' T : Finset (Fork g A)}

variable [Fintype α] [Fintype ι] [Nonempty ι]

theorem packets (J : Route F) (one : 1 ≤ K) (pack : Packing E (8*K+2) D)
    (cmp : Comparable p A K) (q : g.Due A P) (s : Settled F P (cuts k r q₀))
    (f : F.Uniform (grade P a)) :
    fewInGap (J.prior P) (J.dest P) level (watches g P (ceiling k r q₀)) (pair P) (D*2+3) := by
  intro T m z e i h
  exact J.packets one pack cmp q (s _ (listed k r q₀ (tier (side i z).2))) f T m z e i h

def unitCost (D b j L : ℕ) :=
  (Short.price b j + Short.price b j*L)*((D*2+3)+(D*2+3))

theorem absorb {Y W B X : ℕ} (a : B ≤ L*W)
    (h : X ≤ (Short.price b j₀ * Y + Short.price b j₀ * C * B) * ((D*2+3)+(D*2+3))) :
    X ≤ unitCost D b j₀ L * (Y+C*W) := by
  rw [unitCost,mul_right_comm,add_mul]
  refine h.trans (Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_add_right ..)) ?_))
  refine le_trans (Nat.mul_le_mul_left _ a) ?_
  rw [show Short.price b j₀*C*(L*W) = Short.price b j₀*L*(C*W) by ring]
  exact Nat.mul_le_mul_left _ (Nat.le_add_left ..)

theorem pairs (one : 1 ≤ K) (pack : Packing E (8*K+2) D) (cmp : Comparable p A K)
    (q : g.Due A P) (p : 2 ≤ b) (test : g.Test A (D*2) b C)
    (size : g.levels.card ≤ 2^j₀) (T : Finset (Fork g A)) :
    T.card ≤ unitCost D b j₀ 2 * ((T.image (pair P)).card + C * weight P) := by
  have v := count_image (few_pairs one pack cmp q T) (fun u _ => u.mem_levels)
    size (g.branches_valid P) (pair_limit one pack cmp q p test T)
  rw [image_id] at v
  exact absorb (g.branches_cost P) v

def charge (D b k r h j : ℕ) := unitCost D b j (2+2*bill k r (h+1))

theorem images (J : Route F) (one : 1 ≤ K) (pack : Packing E (8*K+2) D)
    (cmp : Comparable p A K) (q : g.Due A P) (p : 2 ≤ b) (test : g.Test A (D*2) b C)
    (size : g.levels.card ≤ 2^j₀) (card : Fintype.card ι ≤ 2^h) (big : 0 < k)
    (s : Settled F P (cuts k r (h+1))) (f : F.Uniform (grade P a)) (paths : F.Paths) :
    (F.nodes.image (pair P)).card ≤ F.roots.card +
      charge D b k r h j₀ * (F.roots.card + C * weight P) := by
  have v := count_image (packets J one pack cmp q s f) (fun u _ => u.mem_levels)
    size (watches_valid g P _) (J.cost_test one pack cmp q paths p test)
  refine (J.cover P).trans (Nat.add_le_add_left ?_ _)
  exact (absorb (watches_cost g P card big r) v).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (J.few P) _))

end
end Voronoi.Recursive
