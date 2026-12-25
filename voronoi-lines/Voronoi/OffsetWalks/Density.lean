import Voronoi.OffsetWalks.Color
import Voronoi.Wages.Statement
import Voronoi.Towers.Height

/-!
# The density in terms of the number of short steps
-/

namespace Voronoi.OffsetWalks

open Finset OffsetOrder Fast
open scoped Classical
noncomputable section

variable {β : Type} {S T E : Finset (β × β)} {a : Bool}
variable {x y u v w b d z g i j : β} {e f k : β × β} {m n h r : ℕ}
variable {D : Ranges β}

variable [Fintype β]

open Towers Log.Cut.Overlap

def demand (r : ℕ) := 11*r+1

def price (r : ℕ) := 2^((r+1)*916)

theorem density (many : 2*Fintype.card β ≤ tower r) (s : Local D E (demand r)) :
    Thin Prod.fst Prod.snd E (price r) :=
  Wages.single many (proper s)

omit [Fintype β] in
theorem sub (a : Local D E h) (s : S ⊆ E) : Local D S h := by
  intro e m T u l
  exact a e (s m) T (fun _ n => mem_near.mpr ((mem_near.mp (u n)).sub s)) l

theorem sufficient (n : ℕ) : 2*n ≤ tower (logStar n+2) := by
  have t := (twice_le_pow n).trans (power_le (ceil n))
  rw [← Towers.rise] at t
  exact t.trans (step _).le

end
end Voronoi.OffsetWalks
