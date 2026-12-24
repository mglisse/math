import Voronoi.Pace.Extras

/-!
# Selecting a fixed number of reference edges before any test
-/

namespace Voronoi.Pace

open Finset Log Log.Cut Log.Cut.Overlap Compression Fast Chase Dash
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {P : α → α → Prop} {a : Bool} {e f g x y z : α}
variable {N B A : ℕ} {U W : Finset ι}
variable {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {Z : Bool → ℕ → α → α} {L R : Bool → α → α}
variable {Q : ι → Finset α → Prop}

variable [Fintype ι]

theorem more (u : Tournament C) (v : Extra V E W C Q Z (tests N n) k h)
    (many : budget B n < W.card)
    (done : ∀ F U Z', Extra V F U C Q Z' N k (h+n) → B < U.card → ThinAt V F A) :
    ThinAt V E (price (Fintype.card ι) A n) := by
  induction n generalizing E W h Z with
  | zero => exact done E W Z v many
  | succ n ih =>
    rw [tests] at v
    rw [price]
    rw [budget] at many
    refine references (W:=W) u ?_
    intro F U uw big L R _ t
    rw [show h+(n+1) = h+1+n by omega] at done
    exact ih (extended v uw t) (by omega) done

theorem select (u : Tournament C) (v : Checked E W (tests N n) k Q)
    (many : budget B n < W.card)
    (done : ∀ F U Z', Extra V F U C Q Z' N k n → B < U.card → ThinAt V F A) :
    ThinAt V E (price (Fintype.card ι) A n) := by
  exact more u (begin_with v) many (by rwa [Nat.zero_add])

end
end Voronoi.Pace
