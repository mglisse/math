import Voronoi.Pace.Reduce

/-!
# The number of possible patterns is now an absolute constant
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

def patterns := 2^152

theorem patterns_eq : Fintype.card (Palette 4) = patterns := by
  simp only [Palette,Stamp,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  rfl

theorem positive : 0 < patterns := pow_pos (by decide) _

def amount (B : ℕ) := patterns * (36*36 * budget B 3)

def last (b A : ℕ) := 2^b * patterns * expand b (expand b (65 + price b A 3))

variable [Fintype ι]

theorem groups (v : Inspect V E W D Y (6*tests N 3) k h M)
    (many : amount B < W.card)
    (room : 396 ≤ N) (big : k ≤ B) (done : Reduce V ι N k h (limit M) B A) :
    ThinAt V E (last (Fintype.card ι) A) := by
  unfold amount at many
  unfold last
  rw [← patterns_eq] at many ⊢
  refine one_color (fun e i => paint 4 M (Y i) e) (n:=36*36 * budget B 3) many ?_
  intro F s U t p _ d
  exact supported (v.sub s t) p d room big done

end
end Voronoi.Pace
