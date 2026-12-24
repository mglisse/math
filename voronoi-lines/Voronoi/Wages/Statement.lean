import Voronoi.Wages.Uniform

/-!
# One coloring with no fast walk through order linear in the tower height
-/

namespace Voronoi.Wages

open Finset Towers Ledger Pace Log.Cut Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {a b k n m i j t h s r M A B N : ℕ}
open Repetition (bits)

variable {α β : Type} {V : Bool → α → β} {E : Finset α}

theorem single {c : α → ℕ} (s : M ≤ tower r)
    (test : Fast.Proper V E c (11*r+1) M) :
    E.card ≤ 2^((r+1)*916) * ((E.image (V false)).card + (E.image (V true)).card) := by
  have many : ratio^r * (36*36*0) < 1 := by rw [mul_zero,mul_zero]; decide
  rw [show (916:ℕ) = 105*1+811 from rfl]
  refine uniform (V:=V) (E:=E) (r:=r) (D:=fun _ : Fin 1 => c) (k:=0) s many ?_
  intro S sub _ W _ n
  obtain ⟨i,m⟩ := card_pos.mp n
  exact ⟨i,m,test.sub sub⟩

theorem single_at_height {c : α → ℕ}
    (test : Fast.Proper V E c (11*logStar M+1) M) :
    E.card ≤ 2^((logStar M+1)*916) *
      ((E.image (V false)).card + (E.image (V true)).card) :=
  single (Towers.ceil M) test

end
end Voronoi.Wages
