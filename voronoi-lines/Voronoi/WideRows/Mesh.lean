import Voronoi.WideRows.Moves

/-!
# A fixed finite cover of the normalized centers
-/

namespace Voronoi.WideRows

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys TurnKeys GraphCopies PlaneCopies Tier RadialKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q : R3} {σ : Bool → Bool}
variable {I I' : Finset S.label} {l l' : S.label}
variable {p : Finset S.label → R3 × ℝ} {w : Finset S.label → ℝ} {Y : Z → R3}
variable {B η ε C : ℝ} {T' : CoreTable.Table S Z n}

def Fine (C : ℝ) (u : R3 → Fin k) :=
  ∀ x y, ‖x‖ ≤ C+201 → ‖y‖ ≤ C+201 → u x = u y → ‖x-y‖ < 1/16

theorem mesh (C : ℝ) : ∃ k, ∃ u : R3 → Fin k, Fine C u :=
  Exponent.mesh R3 (C+201) (by norm_num : (0:ℝ) < 1/16)

def tag (u : R3 → Fin k) (T : CoreTable.Table S Z n) (Y : Z → R3) (e : Z) (i : Fin n) :=
  u (view S (Y e) (T.X i e))

theorem common {u : R3 → Fin k} (g : Fine C u) (p : Guard.Wide C S)
    (r : RadialKeys.Series T' V E L S.d Y G) (h : 2 ≤ G) (x₀ : Fin k)
    (f : ∀ e ∈ E, ∀ i, tag u T' Y e i = x₀) :
    Gain T' E S.d Y 4 := by
  have b (e) (m : e ∈ E) (i) : ‖view S (Y e) (T'.X i e)‖ ≤ C+201 :=
    bounded (r.outer _ m i).mem (p _ (r.outer _ m i).mem) (r.near _ m i)
  apply gain_of r h
  intro e m i j
  exact g _ _ (b _ m i) (b _ m j) ((f _ m i).trans (f _ m j).symm)

end
end Voronoi.WideRows
