import Voronoi.Overlap.Windows

/-!
# Nonalternation at one or two endpoints
-/

namespace Voronoi.Log.Cut.Overlap

open Finset Exponent Exponent.Count
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}

variable {v w : α → β} {E F S T : Finset α} {i : ι} {U W : Finset ι}
variable {e f g a c : α} {z : α → ℝ} {M : Measure β h}

variable {A : β → Window}

/-- At two different vertices on the same side, the two positions
cannot both lie inside the other vertex's interval. -/
theorem Braced.apart (a : Braced v A S T z) (sub : S ⊆ T)
    (me : e ∈ S) (mf : f ∈ S) (ne : v e ≠ v f) (ef : z e < z f) :
    (A (v e)).r ≤ z f ∨ z e ≤ (A (v f)).l := by
  by_contra! h
  obtain ⟨l,ml,vl,lo⟩ := a.first _ mf
  obtain ⟨r,mr,vr,hi⟩ := a.last _ me
  exact ne (a.nested ml (sub me) (sub mf) mr vl vr.symm (lo.trans_lt h.2) ef
    (h.1.trans_le hi))

/-- The extra constraint on three edges uses the first reference at e. -/
theorem Braced.before (a : Braced v A S T z) (sub : S ⊆ T)
    (me : e ∈ S) (mf : f ∈ S) (mg : g ∈ S) (ne : v e ≠ v f) (eq : v g = v f)
    (ge : z g < z e) (ef : z e < z f) : z g ≤ (A (v e)).l := by
  obtain ⟨l,ml,vl,lo⟩ := a.first _ me
  by_contra! h
  have t := a.nested ml (sub mg) (sub me) (sub mf) vl eq (lo.trans_lt h) ge ef
  exact ne (t.symm.trans eq)

/-- We need only the noncontainment case when two edges have the
same endpoint with a smaller interval. -/
theorem Fit.same (a : Fit M v w S T z) (simp : SimplePair v w S)
    (me : e ∈ S) (mf : f ∈ S) (eq : v e = v f)
    (p : (M.L (v e)).within (M.R (w e))) (q : (M.L (v f)).within (M.R (w f))) :
    e = f := by
  have sep {e f} (me : e ∈ S) (mf : f ∈ S) (eq : v e = v f)
      (p : (M.L (v e)).within (M.R (w e))) (q : (M.L (v f)).within (M.R (w f)))
      (ef : z e < z f) : e = f := by
    refine simp me mf eq (by_contra fun ne => ?_)
    have b := a.left.inside e me
    have c := a.left.inside f mf
    rw [eq] at b
    rw [← eq] at c
    rcases a.right.apart a.sub me mf ne ef with t|t
    · exact (c.2.trans_le p.2).not_ge t
    · exact (q.1.trans_lt b.1).not_ge t
  rcases lt_trichotomy (z e) (z f) with lt|s|gt
  · exact sep me mf eq p q lt
  · exact a.inj me mf s
  · exact (sep mf me eq.symm q p gt).symm

/-- After reversing the line and/or exchanging the two classes,
a crossing of intervals is in this order. -/
structure Cross (M : Measure β h) (i j : β) : Prop where
  start : (M.L i).l < (M.R j).l
  overlap : (M.R j).l < (M.L i).r
  finish : (M.L i).r < (M.R j).r
  longer : M.rsize j ≤ M.lsize i

theorem Fit.first (a : Fit M v w S T z) (simp : SimplePair v w S)
    (me : e ∈ S) (mf : f ∈ S) (eq : w e = w f)
    (p : Cross M (v f) (w f)) (lt : z e < z f) :
    (M.L (v e)).r ≤ z f := by
  have low := (a.right.inside e me).1
  rw [eq] at low
  exact (a.left.apart a.sub me mf (fun d => lt.ne (congrArg z (simp me mf d eq))) lt).resolve_right
    (p.start.trans low).not_ge

theorem Fit.second (a : Fit M v w S T z) (simp : SimplePair v w S)
    (me : e ∈ S) (mf : f ∈ S) (eq : v e = v f)
    (p : Cross M (v e) (w e)) (lt : z e < z f) :
    z e ≤ (M.R (w f)).l := by
  have high := (a.left.inside f mf).2
  rw [← eq] at high
  exact (a.right.apart a.sub me mf (fun d => lt.ne (congrArg z (simp me mf eq d))) lt).resolve_left
    (high.trans p.finish).not_ge

end
end Voronoi.Log.Cut.Overlap
