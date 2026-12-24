import Voronoi.Alternation.Growth
import Voronoi.Log.Return

/-!
# Moving tracks on the two sides of a projection
-/

namespace Voronoi.Alternation

open Finset Log Exponent Exponent.Count Exponent.Nearest LiftedSlice
open scoped Classical

variable {how : WalkTest.Method}
variable {α β ι : Type} {r m k h : ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {v w : α → β}

theorem track_bound [Fintype α] [Fintype ι] (R : ι → Layer v w E)
    (size : (Fintype.card α)^2 ≤ 2^h) (big : layers how k r ≤ Fintype.card ι)
    (test : ∀ S : Finset α, S.card ≤ 4 → ∀ U : Finset ι, k < U.card →
      ∃ i ∈ U, ∀ e ∈ S, Nonempty ((R i).Moves S e)) :
    Charged univ v w (cost how (Fintype.card ι) r h) := by
  letI : LinearOrder α := LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective
  have g : Cut.Good (Tracks.data (fun i => (R i).tracks) size) v w univ k := by
    apply Tracks.good
    intro S _ small U hu
    obtain ⟨i,hi,paths⟩ := test S small U hu
    exact ⟨i,hi,(R i).drawing S paths⟩
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp ((show 0 < layers how k r by unfold layers; positivity).trans_le big)
  refine orient g (fun e f _ _ l r => (R i).simple (Prod.ext l r)) big

variable [LinearOrder ι]
variable {A : β → Site E} {V : Finset β} {s : β → Bool} {G : Gate E}
variable {L H : ι → ℝ} {X : ι → α → E}

theorem step_bound [Fintype α] [Fintype ι] (codes : Gate.Codes E m) (sk : Skew A)
    (simple : Function.Injective (fun e => (v e,w e)))
    (ord : ∀ ⦃i j⦄, i < j → H i < L j)
    (pass : ∀ t e, Step G A V s (v e) (w e) (X t e) (L t) (H t))
    (size : (Fintype.card α)^2 ≤ 2^h) (big : layers how (loss m) r ≤ Fintype.card ι) :
    Charged univ v w (cost how (Fintype.card ι) r h) :=
  track_bound (fun t => Layer.fixed G A s (X t) (L t) (H t) sk simple) size big
    (fun _ small _ many => steps codes sk simple ord pass small many)

end Voronoi.Alternation
