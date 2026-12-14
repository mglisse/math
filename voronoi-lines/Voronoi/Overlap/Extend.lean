import Voronoi.Overlap.Center

/-!
# Extending the four-edge tests to a common drawing
-/

namespace Voronoi.Log.Cut.Overlap

open Finset Exponent Exponent.Count
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}

variable {v w : α → β} {E F S T : Finset α} {i : ι} {U W : Finset ι}
variable {e f g a c : α} {z : α → ℝ} {M : ι → Measure β h}
variable {P : ι → α → α → Prop}
variable {D : Data α ι h}

/-- On one test the numbers z must respect the cut in the direction
of the comparison. Symmetry of cuts is unnecessary. -/
structure Drawing (D : Data α ι h) (v w : α → β) (T : Finset α) (i : ι) (z : α → ℝ) :
    Prop where
  lt : ∀ {e f}, e ∈ T → f ∈ T → D.P i e f → z e < z f
  cut : ∀ {e f}, e ∈ T → f ∈ T → D.P i e f → z e ≤ D.p i (e,f) ∧ D.p i (e,f) ≤ z f
  left : Nested v T z
  right : Nested w T z

theorem ordered (lt : ∀ {e f}, e ∈ T → f ∈ T → D.P i e f → z e < z f)
    (me : e ∈ T) (mf : f ∈ T) (a : z e < z f) : D.P i e f := by
  by_contra q
  exact a.not_gt (lt mf me (D.tournament.flip _ (fun h => a.ne (congrArg z h)) q))

theorem Local.nested (p : Local D v w T i)
    (lt : ∀ {e f}, e ∈ T → f ∈ T → D.P i e f → z e < z f) : Nested v T z := by
  intro a b c d ma mb mc md r s ab bc cd
  obtain ⟨S,la,lb,lc,ld,t,g,m,_⟩ := p.four ma mb mc md
  exact m la lb lc ld r s (g.lt la lb (ordered lt ma mb ab))
    (g.lt lb lc (ordered lt mb mc bc)) (g.lt lc ld (ordered lt mc md cd))

/-- If two midpoints were forced to coincide, their outside bounding
edges together with the two edges themselves would already fail. -/
theorem Local.draw (p : Local D v w T i) : ∃ z, Drawing D v w T i z := by
  choose! z lo hi el er using fun e (m : e ∈ T) => center _ _ (p.gap m)
  have cut {e f} (me : e ∈ T) (mf : f ∈ T) (a : D.P i e f) :
      z e ≤ D.p i (e,f) ∧ D.p i (e,f) ≤ z f :=
    ⟨hi _ me _ (mem_image.mpr ⟨f,mem_filter.mpr ⟨mf,a⟩,rfl⟩),
      lo _ mf _ (mem_image.mpr ⟨e,mem_filter.mpr ⟨me,a⟩,rfl⟩)⟩
  have lt {e f} (me : e ∈ T) (mf : f ∈ T) (ef : D.P i e f) : z e < z f := by
    obtain ⟨l,r⟩ := cut me mf ef
    by_contra! h
    have le := er _ me _ (mem_image.mpr ⟨f,mem_filter.mpr ⟨mf,ef⟩,rfl⟩)
      (l.antisymm (r.trans h))
    have ri := el _ mf _ (mem_image.mpr ⟨e,mem_filter.mpr ⟨me,ef⟩,rfl⟩)
      ((h.trans l).antisymm r)
    obtain ⟨a,ma,u⟩ := mem_image.mp le
    obtain ⟨b,mb,v⟩ := mem_image.mp ri
    obtain ⟨la,ae⟩ := mem_filter.mp ma
    obtain ⟨rb,fb⟩ := mem_filter.mp mb
    obtain ⟨S,sa,se,sf,sb,y,d,_⟩ := p.four la me mf rb
    have t := (d.between sa se ae).2.trans_lt ((d.lt se sf ef).trans_le (d.between sf sb fb).1)
    rw [u,v] at t
    exact t.not_ge h
  have q : Local D w v T i := by
    intro S a b
    obtain ⟨y,d,l,r⟩ := p _ a b
    exact ⟨y,d,r,l⟩
  exact ⟨z,lt,cut,p.nested lt,q.nested lt⟩

end
end Voronoi.Log.Cut.Overlap
