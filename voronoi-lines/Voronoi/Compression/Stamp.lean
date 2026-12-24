import Voronoi.Compression.Width

/-!
# Finite data shared by all selected edges and layers
-/

namespace Voronoi.Compression

open Finset Log Log.Cut Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {P : α → α → Prop} {a : Bool} {e f g x y z : α}
variable {p q : Track α}

abbrev Stamp (h : ℕ) := Fin (h+1) → Bool → Bool × Bool × Bool × Bool

def stamp (h : ℕ) (p : Track α) (e : α) : Stamp h := fun j a =>
  let i := j.val
  (decide (high p a i e), decide (width p i e ≤ width p (i+1) e),
    decide (64 * width p i e < width p (i+1) e),
    decide (2 * span p a i e ≤ span p (!a) i e))

def alike (h : ℕ) (p : Track α) (e : α) (q : Track α) (f : α) :=
  stamp h p e = stamp h q f

theorem alike.sign (x : alike h p e q f) (s : i ≤ h) :
    high p a i e ↔ high q a i f := by
  have t := congrArg (fun c : Stamp h => (c ⟨i,Nat.lt_succ_of_le s⟩ a).1) x
  simpa [stamp] using t

theorem alike.rise (x : alike h p e q f) (s : i ≤ h) :
    width p i e ≤ width p (i+1) e ↔ width q i f ≤ width q (i+1) f := by
  have t := congrArg (fun c : Stamp h => (c ⟨i,Nat.lt_succ_of_le s⟩ false).2.1) x
  simpa [stamp] using t

theorem alike.rapid (x : alike h p e q f) (s : i ≤ h) :
    64 * width p i e < width p (i+1) e ↔ 64 * width q i f < width q (i+1) f := by
  have t := congrArg (fun c : Stamp h => (c ⟨i,Nat.lt_succ_of_le s⟩ false).2.2.1) x
  simpa [stamp] using t

theorem alike.short (x : alike h p e q f) (s : i ≤ h) :
    2 * span p a i e ≤ span p (!a) i e ↔ 2 * span q a i f ≤ span q (!a) i f := by
  have t := congrArg (fun c : Stamp h => (c ⟨i,Nat.lt_succ_of_le s⟩ a).2.2.2) x
  simpa [stamp] using t

/-- At each step we may take the last half or read the first half backwards. -/
abbrev Palette (H : ℕ) := Stamp (2*H) × Stamp H × Stamp H

def paint (H M : ℕ) (p : Track α) (e : α) : Palette H :=
  (stamp (2*H) p e,stamp H (suffix H p) e,stamp H (back H M p) e)

end
end Voronoi.Compression
