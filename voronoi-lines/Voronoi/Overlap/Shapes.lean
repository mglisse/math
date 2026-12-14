import Voronoi.Overlap.Density

/-!
# Choosing the longer endpoint and an orientation for the order
-/

namespace Voronoi.Log.Cut.Overlap

open Finset Exponent Exponent.Count
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}

variable {v w : α → β} {E F S T : Finset α} {i : ι} {U W : Finset ι}
variable {e f g a c : α} {z : α → ℝ} {M : Measure β h}

theorem Measure.l_rev (M : Measure β h) (a : β) : M.rev.lsize a = M.lsize a := by
  have x := M.bound _ (M.left a).1
  have y := M.bound _ (M.left a).2
  simp only [Measure.lsize,Measure.rev,Window.rev,neg_neg]
  omega

theorem Measure.r_rev (M : Measure β h) (a : β) : M.rev.rsize a = M.rsize a := by
  have x := M.bound _ (M.right a).1
  have y := M.bound _ (M.right a).2
  simp only [Measure.rsize,Measure.rev,Window.rev,neg_neg]
  omega

/-- Two containments and four orders of crossings with the longer
endpoint chosen first. -/
abbrev Shape := Bool ⊕ (Bool × Bool)

def shape (M : Measure β h) (x y : β) (g : Group h) : Shape → Prop
  | .inl false => (M.L x).within (M.R y)
  | .inl true => (M.R y).within (M.L x)
  | .inr (false,false) => Classified M x y g
  | .inr (true,false) => Classified M.swap y x g
  | .inr (false,true) => Classified M.rev x y g
  | .inr (true,true) => Classified M.swap.rev y x g

theorem shapes (M : Measure β h) (x y : β)
    (lo : (M.L x).l < (M.R y).r) (hi : (M.R y).l < (M.L x).r) :
    ∃ t g, shape M x y g t := by
  rcases le_or_gt (M.R y).l (M.L x).l with u|u
  · rcases le_or_gt (M.L x).r (M.R y).r with v|v
    · exact ⟨.inl false,.inl (false,false),u,v⟩
    rcases u.eq_or_lt with r|r
    · exact ⟨.inl true,.inl (false,false),r.ge,v.le⟩
    rcases le_total (M.lsize x) (M.rsize y) with q|q
    · exact ⟨.inr (true,false),Cross.assign (M:=M.swap) (i':=y) (j:=x) ⟨r,lo,v,q⟩⟩
    · refine ⟨.inr (false,true),Cross.assign (M:=M.rev) (i':=x) (j:=y)
        ⟨neg_lt_neg v,neg_lt_neg lo,neg_lt_neg r,?_⟩⟩
      rwa [Measure.l_rev,Measure.r_rev]
  · rcases le_or_gt (M.R y).r (M.L x).r with v|v
    · exact ⟨.inl true,.inl (false,false),u.le,v⟩
    rcases le_total (M.rsize y) (M.lsize x) with q|q
    · exact ⟨.inr (false,false),Cross.assign (M:=M) (i':=x) (j:=y) ⟨u,hi,v,q⟩⟩
    · refine ⟨.inr (true,true),Cross.assign (M:=M.swap.rev) (i':=y) (j:=x)
        ⟨neg_lt_neg v,neg_lt_neg hi,neg_lt_neg u,?_⟩⟩
      rw [Measure.l_rev,Measure.r_rev]
      exact q

end
end Voronoi.Log.Cut.Overlap
