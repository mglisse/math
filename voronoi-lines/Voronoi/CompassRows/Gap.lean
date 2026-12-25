import Voronoi.CompassRows.Centers

/-!
# Transferring the cost of a turn to a neighboring column
-/

namespace Voronoi.CompassRows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths SpatialTree Tier Plot Tickets Dial Duo
open scoped Classical
noncomputable section

variable {d n m b h L J k q j F N : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a a' : ℕ → ℕ} {e : Bool} {i i' : Finset S.label}
variable {p : Plot.Parameters (some d)} {f : Plot.Model S p} {s : Plot.Scene f}
variable {w w' : s.Cell → ℕ} {u v r : Finset S.label → s.Cell} {D₁ : Finset S.label → ℝ}
variable {Z β : Type} {E W : Finset Z} {x y z : Z} {a₀ : Bool}
variable {V : Bool → Z → β} {l : Z → S.label × S.label}
variable {X : Fin n → Z → Finset S.label} {B : BranchRows.Selection n b k}
variable {i₀ i₁ i₂ : Fin n} {j₀ j₁ : Fin b}
variable {I : Finset (Finset S.label)} {D : ℕ}
variable {A R₀ : Finset S.label → Finset S.label → Prop}

namespace Window

variable (g : Window s I u A R₀ X V l E)
include g

theorem gap (B : BranchRows.Selection n b k) (t : DuoRows.Scale p H R k)
    (m : x ∈ E) (a : y ∈ E) (eq : V e x = V e y) (lt : j₀ < j₁) :
    Duo.Gap f (sizeAt s u X B x) (X (B.rows j₀) x) (X (B.rows j₁) y) := by
  have v₀ := B.gap lt
  let i : Fin n := ⟨(B.rows j₀).val+1,by omega⟩
  let j : Fin n := ⟨(B.rows j₀).val+2,by omega⟩
  have v₁ : B.rows j₀ < i := Nat.lt_succ_self _
  have v₂ : i < j := Nat.lt_succ_self _
  have z₀ := g.test.cross (g.mem m _) (g.mem m _) (g.mem m _)
    (g.next _ _ v₁ _ m) (g.next _ _ v₂ _ m)
  have w₀ : (u (X j x)).radius ≤ (u (X (B.rows j₁) y)).radius := by
    have d₀ : j.val+0+1 < (B.rows j₁).val := by unfold j; dsimp; omega
    simpa only [pow_zero,one_mul] using g.rows.growth m a eq 0 d₀
  have p₀ := g.hit m (B.rows j₀)
  have z := (mul_le_mul_of_nonneg_right t.large (pos ..).le).trans (g.low B t (e:=false) m m rfl j₀)
  apply le_trans _ (z₀.trans (w₀.trans (g.time a _)))
  exact mul_le_mul_of_nonneg_left (Dial.mono f p₀
    ((S.positive_d _ p₀).le.trans (le_max_left ..)) (max_le_max le_rfl z)) (by norm_num)

end Window

end
end Voronoi.CompassRows
