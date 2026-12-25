import Voronoi.RawArms.Length

/-!
# A comparison of incident edges by their changed endpoint
-/

namespace Voronoi.RawArms

open Finset Reach Fast Chase WeakOrder Slopes
open scoped Classical
noncomputable section

variable {α β ι : Type} {E F S T U W : Finset (α × α)}
variable {V : Bool → α × α → β} {P : α × α → α × α → Prop}
variable {a b τ : Bool} {e f g x y z u v w : α × α}
variable {i j : ι} {I J : Finset ι} {k r n h m l d : ℕ}
variable {p : α → Form} {t : ι → α × α → ℝ} {Y : α × α → ι → Sketch α h}
variable {o o' : Sketch α h}

open OffsetOrder AffineStars

theorem rise (v : WeakOrder.Up o Prod.fst Prod.snd S) (m : e ∈ S) (s : ends a e = ends a f)
    (l : score o a e < score o a f) : ascend (length o ends) e f := by
  have t := v m
  change o.r e.2 - o.r e.1 < o.r f.2 - o.r f.1
  cases a
  · have x : o.r e.2 < o.r f.2 := l
    rw [show e.1 = f.1 from s] at t ⊢
    omega
  have x := o.rev_lt.mp (show o.rev.r e.1 < o.rev.r f.1 from l)
  rw [← show e.2 = f.2 from s]
  omega

def gap (p : α → Form) (e : α × α) : Form := p e.2 - p e.1

end
end Voronoi.RawArms
