import Voronoi.WalkSteps.Flip

/-!
# Local scalar inequalities compose with no loss along a walk
-/

namespace Voronoi.WalkSteps

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Synchrony
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {x y z : S.label}
variable {c ε η J s : ℝ} {w : Finset S.label → ℝ}
variable {F G : S.label → S.label → Prop} {n m k l : ℕ}
variable {i j : Fin n} {U W E : Finset (S.label × S.label)} {e f : S.label × S.label}
variable {d₀ : LocalSteps S c ε η J s w F n}

variable {V : R3} {X Y Z : Reading}

theorem trans (pc : 0 < c) (a : Reading.Separated c V X Y) (b : Reading.Separated c V Y Z) :
    Reading.Separated c V X Z := by
  refine ⟨?_,?_⟩
  · linarith only [a.1,b.2,mul_nonneg pc.le (norm_nonneg (Y.N-Z.N))]
  linarith only [a.2,b.2,mul_le_mul_of_nonneg_left
    (norm_sub_le_norm_sub_add_norm_sub X.N Y.N Z.N) pc.le]

theorem swing (pc : 0 < c) (unit : ‖V‖ = 1) (r : 0 < X.r)
    (a : Reading.Separated c V X Y) :
    Swing c X.D X.r X.N Y.N (Reading.t V X) (Reading.t V Y) := by
  have g : Reading.t V X-Reading.t V Y ≤ ‖X.N-Y.N‖ := by
    unfold Reading.t
    rw [← inner_sub_right]
    exact (real_inner_le_norm V _).trans_eq (by rw [unit,one_mul])
  exact ⟨(div_le_iff₀' (by positivity : 0 < 4*X.r)).mp (a.1.trans g),
    by linarith only [a.2,mul_nonneg pc.le (norm_nonneg (X.N-Y.N))],g⟩

def takeAt (d : LocalSteps S c ε η J s w F n) (i : Fin n) (e : Edges F) :=
  reading S w (d.row i e) (d.which i e)

theorem incident (d : LocalSteps S c ε η J s w F n) {e f : Edges F}
    (lt : i < j) (p : OffsetWalks.Meet e.val f.val) :
    Reading.Separated c d.V (takeAt d i e) (takeAt d j f) := by
  rcases p with h|h
  · exact d.order lt (x:=e.val.1) (.inl rfl) (.inl h)
  exact d.order lt (x:=e.val.2) (.inr rfl) (.inr h)

end
end Voronoi.WalkSteps
