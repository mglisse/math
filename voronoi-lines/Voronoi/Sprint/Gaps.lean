import Voronoi.Sprint.Span

/-!
# Two gaps at the preceding index fit into a single interval
-/

namespace Voronoi.Sprint

open Finset Fast Compression Chase
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T U W : Finset α}
variable {P Q : α → α → Prop} {a : Bool} {e f g x y z u v w : α}
variable {c : α → ℕ} {p q : Track α} {Z : Bool → ℕ → α → α}
variable {C : Stamp h}

theorem twice (b : 0 < n) (t : 2*n ≤ m) : Nat.log 2 n < Nat.log 2 m := by
  apply (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : m ≠ 0)).mpr
  rw [Nat.pow_succ']
  exact (Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 b.ne')).trans t

/-- At index j+1 the gap at e fits in two gaps at index j.
The latter are both small compared with the interval at f. -/
theorem Frame.gaps (d : Frame V S T Q p h M C) (o : Outer p T a j)
    (l : j+2 ≤ h) (m : e ∈ T) (s : u ∈ T) (t : v ∈ T)
    (top : p a (j+1) e < p (!a) j u)
    (mid : p a j u ≤ p (!a) j v)
    (bot : p a j v ≤ p (!a) (j+1) e)
    (b : 64 * width p j u < span p a j f)
    (c : 64 * width p j v < span p a j f) :
    score h p a j e < score h p a j f := by
  have x := d.rich.alternate (d.stamps _ (d.support.1 m)) (show j < h by omega) (o m)
  rw [Bool.not_not] at x
  have y := (o s).gap
  have z := (o t).gap
  rw [Bool.not_not] at y z
  have r := x.gap
  have q : width p (j+1) e < width p j u + width p j v := by omega
  have i := d.interval o l m
  exact Nat.add_lt_add_right (twice (by omega : 0 < span p a j e) (by omega)) _

end
end Voronoi.Sprint
