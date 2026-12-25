import Voronoi.LocalJumps.Flags

/-!
# Counting all crossed rank thresholds together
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

/-- No individual status can increase. Their sum sees every change. -/
def phase (P : α → Finset ι) (M : Finset ℕ) (u : Fork g A) :=
  ∑ d ∈ M, u.status P d

omit [Fintype α] [Fintype ι] [Nonempty ι] in
theorem steps (P : α → Finset ι) (d : ℕ) (l : u ≤ v) : v.status P d ≤ u.status P d := by
  have x := ordered P false l
  have y := ordered P true l
  unfold status
  split_ifs <;> omega

omit [Nonempty ι] in
theorem settle (br : Plot.Branching (Fork g A) b)
    (base : ∀ G : Plot (Fork g A), G.Refines F → Settled G P (cuts k r q₀) → G.Cost R n) :
    F.Cost (Plot.series b R (2*(r+1))) n := by
  let M := cuts k r q₀
  apply Plot.stages br (phase P M)
  · intro u _ v l _
    exact sum_le_sum fun d _ => steps P d l
  · intro u _
    have x : phase P M u ≤ ∑ _ ∈ M, 2 := by
      apply sum_le_sum
      intro d _
      unfold status
      split_ifs <;> omega
    rw [sum_const,smul_eq_mul,mul_comm] at x
    exact (x.trans (Nat.mul_le_mul_left 2 (Recursive.few ..))).trans (Nat.le_add_left ..)
  intro G r h
  apply base G r
  intro d hd u m a p
  have x := ordered P false (G.up m)
  have y := ordered P true (G.up m)
  have t : u.status P d = (G.top u).status P d := by
    refine le_antisymm (le_of_not_gt fun l => ?_) (steps P d (G.up m))
    have z : phase P M (G.top u) < phase P M u :=
      sum_lt_sum (fun j _ => steps P j (G.up m)) ⟨d,hd,l⟩
    exact z.ne' (h u m)
  unfold status at t
  cases a <;> split_ifs at t <;> omega

end
end Voronoi.LocalJumps
