import Voronoi.Overlap.Meeting

/-!
# The two overlap inequalities along a path
-/

namespace Voronoi.Log.Cut.Overlap

open Finset Exponent Exponent.Count
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}

variable {v w : α → β} {E F S T : Finset α} {i : ι} {U W : Finset ι}
variable {e f g a c : α} {z : α → ℝ} {M : Measure β h}
variable {i' j : β}

theorem Cross.pos (c : Cross M i' j) : 0 < M.gap i' j :=
  Nat.sub_pos_of_lt (Measure.rank_lt (M.right j).1 (M.left i').2 c.overlap)

theorem Cross.shorter (c : Cross M i' j) : M.gap i' j < M.rsize j := by
  have a := Measure.rank_lt (M.right j).1 (M.left i').2 c.overlap
  have b := Measure.rank_lt (M.left i').2 (M.right j).2 c.finish
  unfold Measure.gap Measure.rsize
  omega

theorem Measure.cap (M : Measure β h) (i' : β) : M.lsize i' < 2^h := by
  unfold Measure.lsize
  exact (Nat.sub_le _ _).trans_lt (M.bound _ (M.left i').2)

/-- Both outer edges precede the middle edge f. The overlap of g is
larger than the entire interval at the other end of e. -/
theorem Fit.jump (a : Fit M v w S T z) (simp : SimplePair v w S)
    (me : e ∈ S) (mf : f ∈ S) (mg : g ∈ S)
    (eq : w e = w f) (eq' : v g = v f)
    (p : Cross M (v f) (w f)) (q : Cross M (v g) (w g))
    (ef : z e < z f) (gf : z g < z f) :
    M.lsize (v e) < M.gap (v g) (w g) := by
  have lo := a.second simp mg mf eq' q gf
  have hi := (a.right.inside e me).1
  rw [eq] at hi
  have se : v e ≠ v f := fun d => ef.ne (congrArg z (simp me mf d eq))
  have earlier := a.left.before a.sub me mf mg se eq' (lo.trans_lt hi) ef
  have left := Measure.rank_lt (M.right (w g)).1 (M.left (v e)).1
    ((a.right.inside g mg).1.trans_le earlier)
  have later := a.first simp me mf eq p ef
  have ux := (a.left.inside f mf).2
  rw [← eq'] at ux
  have right := Measure.rank_lt (M.left (v e)).2 (M.left (v g)).2
    (later.trans_lt ux)
  have pos := q.pos
  unfold Measure.lsize Measure.gap at *
  omega

/-- At f the left overlap before it and the right overlap after it
use disjoint parts of its own overlap. -/
theorem Fit.parts (a : Fit M v w S T z) (simp : SimplePair v w S)
    (me : e ∈ S) (mf : f ∈ S) (mg : g ∈ S)
    (eq : w e = w f) (eq' : v g = v f)
    (p : Cross M (v f) (w f)) (q : Cross M (v e) (w e)) (r : Cross M (v g) (w g))
    (ef : z e < z f) (fg : z f < z g) :
    M.gap (v e) (w e) + M.gap (v g) (w g) ≤ M.gap (v f) (w f) := by
  have lo := a.first simp me mf eq p ef
  have hi := a.second simp mf mg eq'.symm p fg
  have mid := Measure.rank_le (M.left (v e)).2 (M.right (w g)).1 (lo.trans hi)
  have left := q.pos
  have right := r.pos
  rw [eq] at left ⊢
  rw [eq'] at right ⊢
  unfold Measure.gap at *
  omega

end
end Voronoi.Log.Cut.Overlap
