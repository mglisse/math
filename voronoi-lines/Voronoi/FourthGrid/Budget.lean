import Voronoi.FourthGrid.Clock

/-!
# The bound on occurrences for an arbitrary compatible traversal
-/

namespace Voronoi.FourthGrid

open Finset Exponent.Spatial Exponent.Count Endpoint LocalRings Towers Tier
open scoped Classical
noncomputable section

variable {E α ι Z β : Type} [MetricSpace E] {S : Finset E}
variable {a c G K : ℝ} {D L b C h m : ℕ} {x y : E}
variable {A : α × α → Finset ι} {p : α → ι → E}

def fee (D m b h : ℕ) :=
  LocalJumps.factor D (Grid.required m b) (logStar (3*h)+1) (3*h) (3*h)

variable [Fintype α] [Fintype ι] [LinearOrder ι] [Nonempty ι]
variable {F : Anchors.Grid S} {w : E → ℕ} {u : ι → E} {U : Finset (α × α)}

theorem budget (z : Anchors.Ranks F 0 w) (mem : ∀ i, u i ∈ S)
    (ord : StrictMono (w ∘ u)) (size : Fintype.card α ≤ 2^h) (card : Fintype.card ι ≤ 2^h)
    (sub : ∀ e, (A e).Nonempty → e ∈ U) (o : 1 ≤ G)
    (pack : Packing E (64*(8*1+2)^4) D) (pk : Packing E (64*(8*(1*G)+2)^4) m)
    (pb : 0 < b) (cost : LocalRings.Geometric (fun _ i => u i) A (D*2) b C G) :
    Rounding.Budget A (fee D m b h * U.card) (fee D m b h * C) := by
  let g := book α z mem ord
  have cmp := common α (point ∘ u) A
  have t := LocalRings.Geometric.test le_rfl cmp o (packing pk) (test o cost) g
  have n : g.levels.card ≤ 2^(3*h) := by
    refine g.levels_card.trans ((Nat.mul_le_mul size (Nat.mul_le_mul card card)).trans_eq ?_)
    rw [mul_comm 3, pow_mul]; ring
  have v := LocalCosts.budget (logStar (3*h)) le_rfl (packing pack) cmp
    (Grid.required_two m pb) t n (card.trans (Nat.pow_le_pow_right (by decide) (by omega))) sub
  intro B P l y
  refine v l ?_
  intro e
  change Timeline.Separated ((B e).image id) (P e.1) ∧ Timeline.Separated ((B e).image id) (P e.2)
  simpa only [image_id] using y e (mem_univ _)

end
end Voronoi.FourthGrid
