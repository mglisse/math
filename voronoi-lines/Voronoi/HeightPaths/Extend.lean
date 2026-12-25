import Voronoi.HeightPaths.Window

/-!
# Nonconstant stations supply their own transversality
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

theorem track (p : Climb S (fun z => inner ℝ z f.N) X Y) (height : inner ℝ X f.N = H)
    (w : ∀ Z ∈ S, Top A B i Z) (low : ∀ Z ∈ S,
      inner ℝ ((A i).foot Z) f.e ≤ b → inner ℝ ((A i).foot Z) f.N < H)
    (l : inner ℝ ((A i).foot X) f.e < b) (r : b ≤ inner ℝ ((A i).foot Y) f.e) :
    Track A B i f X b H := by
  have dir := direction (l.trans_le r)
  exact ⟨dir,l.le,fun _ m => travel p w height.ge
    (fun _ z e => low _ z (e.le.trans m.2)) dir m.1 (m.2.trans r)⟩

theorem Window.extend (w : Window A B i j f a b c h X)
    (p : Climb {z | Window A B i j f a u s h z} (fun z => inner ℝ z f.N) X Y)
    (d : h.base ≤ H) (height : inner ℝ X f.N = H)
    (l : b ≤ inner ℝ ((A i).foot Y) f.e) (r : c ≤ -inner ℝ ((B j).foot Y) f.e) :
    Full A B i j f X a (h.stop a b H) (h.stop (-a) c H) H := by
  refine ⟨w.win,height,w.left,w.right,?_,?_⟩
  · exact track p height (fun _ m => top m.win)
      (fun _ m u => m.lowLeft.trans_le (Roof.below d u))
      (Roof.before w.leftCap (w.highLeft.trans_eq height)) ((Roof.cap ..).trans l)
  apply track (f:=turn f) p height (fun _ m => top (CenterSlice.flip m.win))
  · intro Z m e
    simp only [turn,inner_neg_right] at e
    exact m.lowRight.trans_le (Roof.below d e)
  · simpa only [turn,inner_neg_right] using Roof.before w.rightCap (w.highRight.trans_eq height)
  · simpa only [turn,inner_neg_right] using (h.cap (-a) c H).trans r

end
end Voronoi.HeightPaths
