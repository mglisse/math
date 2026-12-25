import Voronoi.StationRows.Near

/-!
# The two angular signs agree on a repeated edge
-/

namespace Voronoi.StationRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps Stations StationStars
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {P₀ : Stations.Data S.label} {τ ρ : Bool}
variable {t₀ : Fin b → Fin n} {J₀ : ℕ}

namespace Window

variable (q₀ : Window T V E L P₀ Y c ε η R H τ)
include q₀
variable (u₀ : Together T V E P₀ ρ)
include u₀

theorem compare (m : e ∈ E) (u : z ∈ E) (h : V true e = V true z) (lt : i < j) :
    Move S (Angular.axes P₀.frame ρ) (P₀.length (T.X i e))
      (T.X i e) (T.l e).1 (T.X j z) (T.l z).1 := by
  let r := q₀.check u₀ m u h lt
  have t := q₀.board.first _ r.mem
  apply (r.turn q₀.board).replace r.mem r.last (r.radius q₀.board) (q₀.board.pl r.mem)
  · rw [← dist_eq_norm]
    exact (u₀.low _ m _ m rfl i i).trans t
  have a : (T.l e).2 = (T.l z).2 := q₀.copies.fixed true m u h
  rw [← dist_eq_norm,a]
  exact (u₀.low _ u _ m h.symm j i).trans t

theorem right : Right T V E P₀.length (Angular.axes P₀.frame τ) := by
  intro e m z u h i j lt
  have r := q₀.left m m rfl lt
  have t := ((r.turn q₀.board).move r.mem).agree (q₀.compare u₀ m m rfl lt)
    r.mem (q₀.board.pl r.mem)
  rw [t]
  exact q₀.compare u₀ m u h lt

end Window

end
end Voronoi.StationRows
