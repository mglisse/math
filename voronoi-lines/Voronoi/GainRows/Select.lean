import Voronoi.GainRows.Contact

/-!
# Extracting rows from the independently sorted columns
-/

namespace Voronoi.GainRows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths SpatialTree Tier Plot Tickets Dial Mast Compression
open scoped Classical
noncomputable section

variable {d n m b h L J k q j F N : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a a' : ℕ → ℕ} {e : Bool} {i i' : Finset S.label}
variable {p : Plot.Parameters (some d)} {f : Plot.Model S p} {s : Plot.Scene f}
variable {w w' : s.Cell → ℕ} {u v r : Finset S.label → s.Cell} {D₁ : Finset S.label → ℝ}
variable {Z β : Type} {E W : Finset Z} {x y z : Z} {a₀ : Bool}
variable {V : Bool → Z → β} {l : Z → S.label × S.label}
variable {X : Fin n → Z → Finset S.label}
variable {i₀ i₁ i₂ : Fin n} {j₀ j₁ : Fin b}
variable {I : Finset (Finset S.label)} {D : ℕ} {O : Z → R3} {T : Z → ℝ}
variable {name : Finset S.label → ℕ}

namespace Sheets

variable (q₀ : Sheets s I name X V l E w)
include q₀

theorem select (t : DuoRows.Scale p H R k) (g : RankRows.Setup R3 D 100 (1000*R))
    (cap : Strips.steps D b ≤ n) :
    Rows s I name (fun i : Fin b => visit s X cap i.succ) V l E
      (center s X cap) (sizeAt s X cap) R := by
  refine ⟨q₀.names,q₀.clean,q₀.free,q₀.rows.copies,fun i _ m => q₀.rows.mem _ _ m,
    fun i _ m => q₀.rows.label _ _ m,fun i j _ m => q₀.rows.same _ _ _ m,?_,
    fun _ _ m _ v eq i => q₀.near g cap m v eq _,?_,?_⟩
  · intro x
    exact mul_pos (by norm_num) (s.far _).pos
  · intro e x m y v eq i
    unfold sizeAt
    rw [← mul_assoc,mul_comm R]
    exact q₀.grow g cap m v eq (Fin.succ_pos i)
  intro e x m y v eq i j lt
  exact lt_of_lt_of_le (lt_mul_of_one_lt_left (s.far _).pos (by linarith only [t.large]))
    (q₀.grow g cap m v eq (Fin.succ_lt_succ_iff.mpr lt))

end Sheets

end
end Voronoi.GainRows
