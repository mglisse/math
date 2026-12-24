import Voronoi.Pace.Both

/-!
# The cost of supporting a single class of records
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

theorem enough (k n : ℕ) : k ≤ budget k n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [budget]
    exact ih.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 36*36))

theorem test_le (N n : ℕ) : N ≤ tests N n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tests]
    exact ih.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 3))

variable [Fintype ι]

theorem supported (v : Inspect V E W D Y (6*tests N 3) k h M)
    (many : 36*36 * budget B 3 < W.card)
    (d : ∀ e ∈ E, ∀ i ∈ W, paint 4 M (Y i) e = G)
    (room : 396 ≤ N) (big : k ≤ B) (done : Reduce V ι N k h (limit M) B A) :
    ThinAt V E (expand (Fintype.card ι) (expand (Fintype.card ι)
      (65 + price (Fintype.card ι) A 3))) := by
  refine references (W:=W) (wins D) ?_
  intro F U uw size L R s t
  have grow : budget B 3 < U.card := by omega
  by_cases small : ThinAt V F 65
  · exact Thin.mono small (Nat.le_add_right ..)
  have room' : 396 ≤ 6*tests N 3 := by
    have := test_le N 3
    omega
  have a := v.sub Subset.rfl uw
  have b := plentiful (wins D) a.localRules ((big.trans (enough B 3)).trans_lt grow)
    room' (fun e x i m => d e x i (uw m)) s t small
  have z := enlarge a s t (fun e x i m => d e x i (uw m))
  exact Thin.mono (last_three b z grow done) (Nat.le_add_left ..)

end
end Voronoi.Pace
