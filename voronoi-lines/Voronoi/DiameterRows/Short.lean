import Voronoi.DiameterRows.Codes

/-!
# Short observed chords give a much smaller common box
-/

namespace Voronoi.DiameterRows

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys Travel TurnKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q B : R3} {σ : Bool → Bool}
variable {p : Finset S.label → R3} {I I' : Finset S.label} {l l' : S.label}
variable {γ ξ : ℝ}

variable (A : Scheme d) (d₀ : PoleRows.Region S A.M p) (com : Breadth.Common S A.c)
    (w : Gaps S.M p T V E L A.K)

include d₀ w

theorem box {u : Color A} (fit : ∀ e ∈ E, ∀ i, Fits A S p T e i (some (true,u))) :
    ∃ O : R3, ∀ e ∈ E, ∀ i, ∀ l, l = (T.l e).1 ∨ l = (T.l e).2 →
      dist (S.Q (T.X i e) l) O ≤ 201*A.γ := by
  by_cases h : ∃ x ∈ E, ∃ i : Fin n, True
  case neg => exact ⟨0,fun e m i => (h ⟨e,m,i,trivial⟩).elim⟩
  obtain ⟨x,m,j,_⟩ := h
  let O := S.Q (T.X j x) (T.l x).1
  refine ⟨O,?_⟩
  intro e l i
  have v := fit e l i
  have eq := v.2.1.trans (fit x m j).2.1.symm
  have a : dist (S.Q (T.X i e) (T.l e).1) O < A.ξ/4 :=
    Scheme.close (feet A d₀ w l i).1 (feet A d₀ w m j).1 (congrArg (fun c => c.2.1) eq)
  have f : span S T e i ≤ 4*A.γ := v.2.2
  rw [span,← dist_eq_norm,dist_comm] at f
  rintro y (rfl|rfl)
  · linarith only [a,A.high.vertical.small,A.reset.pos]
  exact (dist_triangle _ (S.Q (T.X i e) (T.l e).1) _).trans
    (by linarith only [f,a,A.high.vertical.small,A.reset.pos])

end
end Voronoi.DiameterRows
