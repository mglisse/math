import Voronoi.LocalJumps.Combine

/-!
# Total observations under a star order on split depths
-/

namespace Voronoi.LocalJumps

open Finset Timeline Endpoint Rounding Log Exponent.Spatial Orders.Space Endpoint.Fork LocalGrid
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

open Recursive (cuts Settled bill watches watches_valid watches_cost ceiling packets)

open Recursive (reduced moments listed intervals)

def expense (D b r h j : ℕ) :=
  combined D b b r h j (4*b) (fee b r h)

theorem split_count (one : 1 ≤ K) (pack : Packing E (8*K+2) D) (cmp : Comparable p A K)
    (q : g.Due A P) (p : 2 ≤ b) (test : Test g A (D*2) b C)
    (size : g.levels.card ≤ 2^j₀) (card : Fintype.card ι ≤ 2^h)
    (sub : ∀ e, (A e).Nonempty → e ∈ U) (r : ℕ) :
    Fintype.card (Fork g A) ≤ expense D b r h j₀ * (U.card + C * weight P) := by
  obtain ⟨F,z,t⟩ := whole g A sub
  have x := assuming_flags one pack cmp q p test size card (by omega : 0 < b)
    (r:=r) (fun _ s => transitions one pack cmp q p test card s) F
  rw [Plot.Cost,z,card_univ] at x
  exact x.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right t _))

def factor (D b r h j : ℕ) := 1 + expense D b r h j * (D*2)^2

/-- Increasing r shortens the lists of proposed cuts at a cost of two
more threshold changes per step. -/
theorem occurrence_count (one : 1 ≤ K) (pack : Packing E (8*K+2) D)
    (cmp : Comparable p A K) (q : g.Due A P) (p : 2 ≤ b) (test : Test g A (D*2) b C)
    (size : g.levels.card ≤ 2^j₀) (card : Fintype.card ι ≤ 2^h)
    (sub : ∀ e, (A e).Nonempty → e ∈ U) (r : ℕ) :
    mass univ A ≤ factor D b r h j₀ * (U.card + C * weight P) := by
  have x := split_count one pack cmp q p test size card sub r
  refine (leaves g one pack sub).trans ?_
  rw [factor,add_mul,one_mul,mul_right_comm (expense ..)]
  exact Nat.add_le_add (Nat.le_add_right ..) (Nat.mul_le_mul_right _ x)

end
end Voronoi.LocalJumps
