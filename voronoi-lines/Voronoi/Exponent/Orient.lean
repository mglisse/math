import Voronoi.Exponent.AngularCuts
import Voronoi.Exponent.NormalStage
import Voronoi.Exponent.Axes

/-!
# Orienting the directions on a common angular patch

For each horizontal direction box use a fixed frame. Reversing all
site directions and the last axis reverses the order statistic without
changing the lines, the first two axes or any geometric comparisons.
-/

namespace Voronoi.Exponent

open scoped Classical

variable {E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Site

noncomputable def rev (i : Site E) : Site E :=
  ⟨i.p,-i.u,(norm_neg _).trans i.unit,by rw [inner_neg_right,i.orth,neg_zero]⟩

noncomputable def face (i : Site E) (e : E) :=
  if 0 ≤ inner ℝ i.u e then i else i.rev

def Same (i j : Site E) : Prop := j.p = i.p ∧ (j.u = i.u ∨ j.u = -i.u)

variable {i j : Site E}

theorem face_same (i : Site E) (e : E) : Same i (i.face e) := by
  unfold face
  split
  · exact ⟨rfl,.inl rfl⟩
  · exact ⟨rfl,.inr rfl⟩

theorem face_pos (i : Site E) (e : E) : 0 ≤ inner ℝ (i.face e).u e := by
  rw [face]
  split
  · assumption
  · next g => simpa [rev] using le_of_not_ge g

theorem Same.reverse (h : Same i j) : Same i j.rev :=
  ⟨h.1,h.2.elim (fun a => .inr (congrArg Neg.neg a)) fun a =>
    .inl ((congrArg Neg.neg a).trans (neg_neg _))⟩

theorem Same.score (h : Same i j) (X : E) : j.score X = i.score X := by
  rw [Site.score,Site.score,h.1,station,station]
  rcases h.2 with a|a <;> simp only [a,inner_neg_left,neg_sq]

theorem Same.foot (h : Same i j) (X : E) : j.foot X = i.foot X := by
  rw [Site.foot,Site.foot,atStation,atStation,station,station,h.1]
  rcases h.2 with a|a <;> simp only [a,inner_neg_left,neg_smul,smul_neg,neg_neg]

theorem Same.angle (h : Same i j) (N : E) : |inner ℝ j.u N| = |inner ℝ i.u N| := by
  rcases h.2 with a|a <;> simp only [a,inner_neg_left,abs_neg]

end Site

namespace Nearest.Skew

theorem different {L : α → Site E} (s : Skew L) {i j : α} (ne : i ≠ j)
    {a b : Site E} (u : (L i).Same a) (v : (L j).Same b) : a.u ≠ b.u := by
  intro eq
  have p := b.direction_sq
  rw [← eq] at p
  have d : inner ℝ a.u b.u = 1 := by rw [← eq]; exact p
  obtain ⟨h,k⟩ := s.angle i j ne
  rcases u.2 with e|e <;> rcases v.2 with g|g <;>
    simp only [e,g,inner_neg_left,inner_neg_right] at d <;> linarith

end Nearest.Skew

namespace Angular

noncomputable def orient (f : Frame E) (b : Bool) (i : Site E) :=
  if b then i.face f.e else (i.face f.e).rev

noncomputable def axes (f : Frame E) (b : Bool) := if b then f else f.flip

theorem same (f : Frame E) (b : Bool) (i : Site E) : i.Same (orient f b i) := by
  cases b
  · exact (i.face_same f.e).reverse
  · exact i.face_same f.e

theorem forward (f : Frame E) (b : Bool) (i : Site E) :
    0 ≤ inner ℝ (orient f b i).u (axes f b).e := by
  cases b
  · change 0 ≤ inner ℝ (-(i.face f.e).u) (-f.e)
    rw [inner_neg_right,inner_neg_left,neg_neg]
    exact i.face_pos _
  · exact i.face_pos _

@[simp] theorem axes_N (f : Frame E) (b : Bool) : (axes f b).N = f.N := by cases b <;> rfl
@[simp] theorem axes_T (f : Frame E) (b : Bool) : (axes f b).T = f.T := by cases b <;> rfl

theorem order_code (f : Frame E) (L : α → Site E) (i j : α) (t : ℝ) :
    ∃ b, statistic (axes f b) (orient f b ∘ L) t i ≤
      statistic (axes f b) (orient f b ∘ L) t j := by
  rcases le_total (statistic f (orient f true ∘ L) t i)
      (statistic f (orient f true ∘ L) t j) with a|a
  · exact ⟨true,a⟩
  · refine ⟨false,?_⟩
    simp only [statistic,axes,orient,Function.comp_apply,if_true,Bool.false_eq_true,if_false,
      Site.rev,Frame.flip,Frame.V,zero_smul,inner_neg_left,neg_le_neg_iff] at a ⊢
    exact a

end Angular
end Voronoi.Exponent
