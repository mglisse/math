import Voronoi.HeightPaths.Roof

/-!
# Bounding both stations and both contact heights
-/

namespace Voronoi.HeightPaths

open Finset Exponent Exponent.Mixed CenterSlice Log
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {A : α → Site E} {B : β → Site E}
variable {i k : α} {j l : β} {f : Frame E}
variable {X Y P Q U N O : E} {t u s a b c H : ℝ} {h : Roof} {D : Site E}
variable {n m q b₀ d : ℕ} {S : Set E}

/-- The selected chord crosses the station a. The contacts stay inside
the two outer station bounds and below their ceilings. The center lies above both ceilings. -/
structure Window (A : α → Site E) (B : β → Site E) (i : α) (j : β) (f : Frame E)
    (a b c : ℝ) (h : Roof) (X : E) : Prop where
  win : Win A B i j X
  left : a < inner ℝ ((A i).foot X) f.e
  right : inner ℝ ((B j).foot X) f.e < a
  leftCap : inner ℝ ((A i).foot X) f.e < b
  rightCap : -inner ℝ ((B j).foot X) f.e < c
  lowLeft : inner ℝ ((A i).foot X) f.N < h.line a (inner ℝ ((A i).foot X) f.e)
  lowRight : inner ℝ ((B j).foot X) f.N < h.line (-a) (-inner ℝ ((B j).foot X) f.e)
  highLeft : h.line a (inner ℝ ((A i).foot X) f.e) < inner ℝ X f.N
  highRight : h.line (-a) (-inner ℝ ((B j).foot X) f.e) < inner ℝ X f.N

theorem Window.expand (w : Window A B i j f a b c h X) (p : b ≤ u) (q : c ≤ s) :
    Window A B i j f a u s h X :=
  ⟨w.win,w.left,w.right,w.leftCap.trans_le p,w.rightCap.trans_le q,w.lowLeft,w.lowRight,
    w.highLeft,w.highRight⟩

theorem direction (p : inner ℝ (D.foot X) U < inner ℝ (D.foot Y) U) : inner ℝ D.u U ≠ 0 := by
  intro e
  simp only [Site.foot,Site.atStation,inner_add_left,real_inner_smul_left,e,mul_zero,
    add_zero,lt_self_iff_false] at p

end
end Voronoi.HeightPaths
