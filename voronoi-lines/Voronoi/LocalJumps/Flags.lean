import Voronoi.LocalJumps.Vertices

/-!
# The cost of simultaneous changes of the two chains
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

def fee (b r h : ℕ) := 4*bill b r (h+1)

theorem transitions (one : 1 ≤ K) (pack : Packing E (8*K+2) D) (cmp : Comparable p A K)
    (q : g.Due A P) (p : 2 ≤ b) (test : Test g A (D*2) b C)
    (card : Fintype.card ι ≤ 2^h) (s : Settled F P (cuts b r (h+1))) :
    (F.flags (grade P) (4*b)).card ≤ fee b r h * (C * weight P) := by
  let f := ceiling b r (h+1)
  obtain ⟨y,a⟩ := assign F P (4*b)
  rw [← billed q a]
  refine (word_count (f:=f) (P:=P) test (bills one pack cmp q a Subset.rfl) ?_).trans ?_
  · intro z hz
    obtain ⟨u,m,rfl⟩ := mem_image.mp hz
    exact permit (ready q (s _ (listed _ _ _ _)) (a u m))
      (ready q (s _ (listed _ _ _ _)) (a u m)) (Plot.mem_flags.mp m).2.1
  have z := moments g P card (show 0 < b by omega) r
  exact (Nat.mul_le_mul_left C (Nat.mul_le_mul_left 2 z)).trans_eq (by unfold fee; ring)

end
end Voronoi.LocalJumps
