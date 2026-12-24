import Voronoi.Pace.Count

/-!
# Continuing to support every fixed number of logarithms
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
variable {Y : ι → Track α} {G : Palette 4}

open Agreement

theorem fee_bound {f : ℕ → ℕ} (a : Bound r f) (b : ℕ) :
    Bound r (fun M => fee b (f M)) := by
  have x := (Bound.const 65).add (price_bound a b 3)
  have y := expand_bound (expand_bound x b) b
  exact price_bound ((Bound.const _).mul y) b 9

theorem cost_bound (b r : ℕ) : Bound r (cost b r) := by
  induction r with
  | zero => exact Fast.cost_bound b 0
  | succ r ih =>
    have l : Bound (r+1) (fun M => cost b r (limit M)) := by
      simpa only [Nat.add_comm 1] using ih.comp limit_bound
    exact fee_bound l b

theorem at_power (b r : ℕ) : Bound r (fun h => cost b (r+1) (2^h)) := by
  obtain ⟨k,s⟩ := (cost_bound b (r+1)).power_bound
  have l : Bound 0 (fun h => Repetition.bits (2^h)) := by
    simp only [Repetition.bits,Nat.log_pow (by decide : 1 < 2)]
    exact Bound.var.add (Bound.const 1)
  exact ((((Bound.step r).input l).add (Bound.const 2)).pow k).mono (fun h => s _)

end
end Voronoi.Pace
