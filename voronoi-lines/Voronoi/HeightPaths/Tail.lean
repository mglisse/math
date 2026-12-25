import Voronoi.CenterSlice.Side
import Voronoi.Log.Test

/-!
# Reaching a chosen height and keeping the rest of the path
-/

namespace Voronoi.HeightPaths

open Finset Exponent Exponent.Mixed CenterSlice Log
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {A : α → Site E} {B : β → Site E}
variable {i k : α} {j l : β} {f : Frame E}
variable {X Y P Q U N O : E} {t u s h a b c H : ℝ} {D : Site E}
variable {n m q b₀ d : ℕ} {S : Set E}

open scoped unitInterval

theorem reach (p : Climb S (fun z => inner ℝ z N) X Y) (l : inner ℝ X N ≤ H)
    (r : H ≤ inner ℝ Y N) :
    ∃ Z ∈ S, inner ℝ Z N = H ∧ Climb S (fun z => inner ℝ z N) Z Y := by
  obtain ⟨q,h,g⟩ := p
  let v (t : I) := inner ℝ (q t) N
  have c : Continuous v := q.continuous.inner continuous_const
  have m : H ∈ Set.Icc (v 0) (v 1) := by simpa [v] using And.intro l r
  obtain ⟨u,_,e⟩ := intermediate_value_Icc (show (0:I) ≤ 1 from zero_le_one) c.continuousOn m
  have low : (0:I) ≤ u := u.2.1
  have high : u ≤ (1:I) := u.2.2
  let w : Path (q u) Y := {
    toFun := fun t => q (max u t)
    continuous_toFun := q.continuous.comp (continuous_const.max continuous_id)
    source' := by rw [max_eq_left low]
    target' := by rw [max_eq_right high,q.target] }
  exact ⟨q u,h u,e,w,fun _ => h _,fun _ _ lt => g (max_le_max le_rfl lt)⟩

end
end Voronoi.HeightPaths
