import Voronoi.Fast.Extensions

/-!
# Counting by the number of rounds of selection
-/

namespace Voronoi.Fast

open Compression Finset Log Log.Cut Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {P : α → α → Prop} {a : Bool} {e f g x y z : α}
variable {c : α → ℕ} {Y : Track α} {Z : Bool → ℕ → α → α}
variable {C : ι → α → α → Prop} {U W : Finset ι}
variable {L R : Bool → α → α} {D : ι → α → ℕ}
variable {N B A : ℕ}

def tests (N : ℕ) : ℕ → ℕ
  | 0 => N
  | n+1 => 3 * tests N n

def budget (k : ℕ) : ℕ → ℕ
  | 0 => k
  | n+1 => 36*36 * budget k n

def price (b r : ℕ) : ℕ → ℕ
  | 0 => r
  | n+1 => expand b (expand b (price b r n))

def length (r : ℕ) := depth r+1
def size (r : ℕ) := tests (sample r) (length r)
def layers (k r : ℕ) := budget (Compression.layers k r) (length r)
def cost (b r M : ℕ) := price b (Compression.total b r M) (length r)

variable [Fintype ι]

theorem selections (p : Trails V E W D Z (tests (sample r) n) k h (length r) M)
    (many : budget (Compression.layers k r) n < W.card) (l : h+n = length r) :
    ThinAt V E (price (Fintype.card ι) (Compression.total (Fintype.card ι) r M) n) := by
  induction n generalizing E W h Z with
  | zero =>
    rw [add_zero] at l
    subst h
    exact Compression.count (wins D) p.done many
  | succ n ih =>
    rw [tests] at p
    rw [price]
    rw [budget] at many
    refine references (W:=W) (wins D) ?_
    intro F U uw big L R _ t
    exact ih (p.add uw t) (by omega) (by omega)

theorem count (p : Safe V E W D (size r) k (length r) M)
    (many : layers k r < W.card) : ThinAt V E (cost (Fintype.card ι) r M) :=
  selections (r:=r) p.begin many (Nat.zero_add _)

end
end Voronoi.Fast
