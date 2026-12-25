import Voronoi.RunLists.Paid

/-!
# One exponential covers polynomially many rows and a single exponential density
-/

namespace Voronoi.RunLists

open Finset Timeline Tickets Branches CellLists Compression StarTriples Endpoint
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν Z : Type}
variable {I J : Finset ι} {i j : ι} {E W : Finset Z} {z u v : Z}
variable {p q r : ι → γ} {e : ι → α × α} {k : ι → κ} {R R' : ι → ι → Prop}
variable {x y : ι → τ} {w w' : γ → τ} {t : ι → ν}
variable {b n C D K L h m N F : ℕ}
variable {V : Bool → Z → β} {l : Z → α × α} {X : Fin b → Z → ι} {a : Bool}
variable {A : α × α → Finset ν} {P : α → Finset ν}

open Tier

def bill (F h b D : ℕ) :=
  CellLists.fee (LocalGrid.price b h) (LocalGrid.price b h*D) F

theorem price {f g : ℕ → ℕ} (a : Rate .height 0 f) (t : Rate .height 1 g) (F : ℕ) :
    Rate .height 1 (fun h => bill F h (f h) (g h)) := by
  have v := LocalCosts.price a Room.var
  exact CellLists.price v (v.mul t) F

structure Cost (F h b D N : ℕ) : Prop where
  big : 2 ≤ b
  le : bill F h b D ≤ N

theorem Cost.toll (a : Cost F h b D N) : CellLists.toll (LocalGrid.price b h) ≤ N := by
  refine le_trans ?_ ((Nat.le_add_right ..).trans a.le)
  exact (Nat.le_mul_of_pos_right _ (by decide : 0 < 4)).trans (Nat.le_mul_of_pos_right _
    (by positivity : 0 < 2*(F+1)))

theorem Cost.load (a : Cost F h b D N) : CellLists.load (LocalGrid.price b h*D) ≤ N :=
  (Nat.le_add_left ..).trans a.le

end
end Voronoi.RunLists
