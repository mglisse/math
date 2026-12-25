import Voronoi.PinnedRows.Angles

/-!
# The first observation can set the shift on a different edge
-/

namespace Voronoi.PinnedRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}

def start (T : Table S Z n) (i : Fin n) (e : Z) :=
  ShiftAngles.origin S (T.X i e) (T.l e).1 (T.l e).2

namespace Fan
variable (p : Fan T V E L Y K G)
include p

theorem chord (m : e ∈ E) (i) :
    ShiftAngles.chord S (T.X i e) (T.l e).1 (T.l e).2 ≤ S.d (T.X i e) :=
  have h := p.outer _ m i
  (S.s.mark _ h.mem).spread _ h.left _ h.right

theorem short (m : e ∈ E) (i) :
    ShiftAngles.chord S (T.X i e) (T.l e).1 (T.l e).2 ≤ S.r (T.X i e) :=
  ((p.chord m i).trans (le_mul_of_one_le_left (p.diam m i).le p.large)).trans
    (p.tall _ (p.outer _ m i).mem)

theorem origin (m : e ∈ E) (i) : ‖start T i e-Y e‖ ≤ 2*S.d (T.X i e) := by
  have a : dist (start T i e) (contact T i e false) =
      ShiftAngles.chord S (T.X i e) (T.l e).1 (T.l e).2 :=
    ShiftAngles.shift_dist (p.outer _ m i)
  rw [dist_eq_norm] at a
  linarith only [norm_sub_le_norm_sub_add_norm_sub (start T i e) (contact T i e false) (Y e),
    a,p.chord m i,p.small m i i]

theorem initial (m : e ∈ E) (u : z ∈ E) (eq : V a e = V a z) (lt : i < j) :
    G*‖start T i e-Y z‖ ≤ 3*S.d (T.X j z) := by
  have h := norm_sub_le_norm_sub_add_norm_sub (start T i e) (Y e) (Y z)
  rw [norm_sub_rev (Y e)] at h
  linarith only [mul_le_mul_of_nonneg_left h p.pg.le,
    mul_le_mul_of_nonneg_left (p.origin m i) p.pg.le,p.later _ _ m _ u eq _ _ lt,
    p.close _ _ u _ m eq.symm j]

end Fan

end
end Voronoi.PinnedRows
