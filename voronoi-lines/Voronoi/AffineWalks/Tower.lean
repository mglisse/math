import Voronoi.AffineWalks.Density
import Voronoi.Towers.Height

/-!
# Two extra tower levels suffice for the ranks of all pairs
-/

namespace Voronoi.AffineWalks

open Finset Log Compression Fast Chase OffsetWalks WalkCharts Slopes StablePaint AffinePieces
open scoped Classical
noncomputable section

variable {α β : Type} {V : Bool → α × α → β} {E F S T U W : Finset (α × α)}
variable {P Q : α × α → α × α → Prop} {a : Bool} {e f g u v x y z : α × α}
variable {k r n h m i j M : ℕ} {Z : Bool → ℕ → α × α → α × α}
variable {A : Palette 4}
variable {ι : Type} [LinearOrder ι] {t z₀ : ι → α × α → ℝ}
variable {p L : α × α → Form} {D : ι → α × α → α × α → ℕ}

open Towers

theorem square (n : ℕ) : 2 * (n*n) ≤ tower (logStar n+2) := by
  have t := (twice_le_pow n).trans (power_le (Towers.ceil n))
  rw [← Towers.rise] at t
  rw [← mul_assoc,Towers.rise]
  refine (Nat.mul_le_mul (twice_le_pow n) (Nat.lt_two_pow_self (n:=n)).le).trans ?_
  rw [← pow_add,← two_mul]
  exact power_le t

theorem rank_cap [Fintype α] (E : Finset (α × α)) (l : logStar (Fintype.card α)+2 ≤ r) :
    2*E.card ≤ tower r := by
  have b := card_le_univ E
  rw [Fintype.card_prod] at b
  exact (Nat.mul_le_mul_left 2 b).trans ((square _).trans (strict.monotone l))

end
end Voronoi.AffineWalks
