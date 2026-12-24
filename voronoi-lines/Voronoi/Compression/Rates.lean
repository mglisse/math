import Voronoi.Compression.Recursion
import Voronoi.Recursive.Prices

/-!
# Dependence on the range M
-/

namespace Voronoi.Compression

open Finset Log Log.Cut Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {P : α → α → Prop} {a : Bool} {e f g x y z : α}
variable {C : ι → α → α → Prop} {U W : Finset ι}
variable {L R : Bool → α → α} {Y : ι → Track α}
variable {N B A : ℕ}

open Agreement Agreement.Bound

theorem shrink (h : ℕ) : Bound 1 (smaller h) := by
  have y : Bound 1 (Nat.log 2) := Bound.var.log.mono fun _ => Nat.le_succ _
  exact ((const 2).mul (y.add (const _))).add (const 1)

theorem expand_bound {f : ℕ → ℕ} (a : Bound r f) (b : ℕ) :
    Bound r (fun M => expand b (f M)) :=
  (const _).add ((const _).mul ((const _).mul a))

theorem total_bound (b r : ℕ) : Bound r (total b r) := by
  induction r with
  | zero => exact (Bound.var.add (const 1)).pow _
  | succ r ih =>
    have l : Bound (r+1) (fun M => total b r (smaller (depth r+4) M)) := by
      simpa only [Nat.add_comm 1] using ih.comp (shrink (depth r+4))
    exact (const _).mul (expand_bound (expand_bound ((const 65).add l) _) _)

theorem at_power (b r : ℕ) : Bound r (fun h => total b (r+1) (2^h)) := by
  obtain ⟨k,s⟩ := (total_bound b (r+1)).power_bound
  have l : Bound 0 (fun h => Repetition.bits (2^h)) := by
    simp only [Repetition.bits,Nat.log_pow (by decide : 1 < 2)]
    exact Bound.var.add (const 1)
  exact ((((Bound.step r).input l).add (const 2)).pow k).mono (fun h => s _)

theorem fixed (b r : ℕ) : ∃ L, ∀ M, total b (r+1) M ≤ L*(steps r M+1) :=
  Recursive.linear_bound (total_bound b (r+1))

end
end Voronoi.Compression
