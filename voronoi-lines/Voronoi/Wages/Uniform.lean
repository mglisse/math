import Voronoi.Wages.Charge

/-!
# An explicit density bound for a graph colored in several layers
-/

namespace Voronoi.Wages

open Finset Towers Ledger Pace Log.Cut Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {a b k n m i j t h s r M A B N : ℕ}
open Repetition (bits)

variable {α β : Type} {V : Bool → α → β} {E : Finset α}

theorem uniform {D : Fin b → α → ℕ} (s : M ≤ tower r)
    (many : ratio^r * (36*36*k) < b)
    (test : Fast.Safe V E univ D ((6*3^12)^r * 1188) k (11*r+1) M) :
    E.card ≤ 2^((r+1)*(105*b+811)) *
      ((E.image (V false)).card + (E.image (V true)).card) := by
  rw [←size_formula,←length_eq] at test
  rw [←layer_formula] at many
  have x := Pace.count test (by rwa [card_univ,Fintype.card_fin])
  rw [Fintype.card_fin] at x
  exact Thin.mono x (cost_bound b (s.trans (Nat.le_mul_of_pos_left _ (by decide))))

end
end Voronoi.Wages
