import Voronoi.Recursive.Moments

/-!
# Stabilizing the comparisons with every chosen threshold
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


def Settled (F : Plot (Fork g A)) (P : α → Finset ι) (M : Finset ℕ) :=
  ∀ d ∈ M, Stable F P d

theorem Settled.sub (s : Settled F P M) (h : G.Refines F) : Settled G P M :=
  fun _ m => (s _ m).sub h

def colourCost (b R : ℕ) : ℕ → ℕ
  | 0 => Plot.series b R 2
  | r+1 => Plot.series b (colourCost b R r) 2

variable [Fintype α] [Fintype ι]

theorem settle (br : Plot.Branching (Fork g A) b)
    (base : ∀ G : Plot (Fork g A), G.Refines F → Settled G P (cuts k r q₀) → G.Cost R n) :
    F.Cost (colourCost b R r) n := by
  induction r generalizing q₀ F with
  | zero =>
    apply by_status (P:=P) (d:=q₀) br
    intro G h s
    exact base G h (by simpa [Settled,cuts])
  | succ r ih =>
    apply by_status (P:=P) (d:=q₀) br
    intro G h s
    apply ih (q₀:=lower k q₀)
    intro J q stable
    refine base J (q.trans h) ?_
    intro d m
    rw [cuts] at m
    rcases mem_insert.mp m with rfl|a
    · exact s.sub q
    · exact stable d a

variable [Nonempty ι]

def watches (g : Grid p) (P : α → Finset ι) (f : ℕ → ℕ) (c : Tag α ι) :=
  watch g P (f (tier c.2)) c

theorem watches_valid (g : Grid p) (P : α → Finset ι) (f : ℕ → ℕ) :
    Valid (watches g P f) g.levels := fun c => watch_valid g P _ c

theorem watches_cost (g : Grid p) (P : α → Finset ι)
    (size : Fintype.card ι ≤ 2^h) (pos : 0 < k) (r : ℕ) :
    weight (watches g P (ceiling k r (h+1))) ≤ (2+2*bill k r (h+1))*weight P := by
  apply le_trans (sum_le_sum (s := univ) fun z _ =>
    card_union_le (g.branches P z) (reduced g P (ceiling k r (h+1)) z))
  rw [sum_add_distrib]
  exact (Nat.add_le_add (g.branches_cost P) (linear g P size pos r)).trans_eq (by ring)

end
end Voronoi.Recursive
