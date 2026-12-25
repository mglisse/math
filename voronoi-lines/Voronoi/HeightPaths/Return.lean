import Voronoi.HeightPaths.Extend

/-!
# Passing from the inner window to the outer one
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

/-- The first path reaches the chosen height before either contact could
pass its terminal station. The second path takes both contacts beyond
these stations. The heights alone must be monotone on the paths. -/
theorem fill (p : Climb {z | Window A B i j f a b c h z} (fun z => inner ℝ z f.N) X Y)
    (q : Climb {z | Window A B i j f a u s h z} (fun z => inner ℝ z f.N) Y Q)
    (d : h.base ≤ H) (low : inner ℝ X f.N ≤ H) (high : H ≤ inner ℝ Y f.N)
    (l : b ≤ inner ℝ ((A i).foot Q) f.e) (r : c ≤ -inner ℝ ((B j).foot Q) f.e) :
    ∃ Z, Full A B i j f Z a (h.stop a b H) (h.stop (-a) c H) H := by
  obtain ⟨Z,w,e,t⟩ := reach p low high
  have stop : Window A B i j f a u s h Q := q.target_mem
  have sub : {z | Window A B i j f a b c h z} ⊆ {z | Window A B i j f a u s h z} :=
    fun _ m => Window.expand m (l.trans stop.leftCap.le) (r.trans stop.rightCap.le)
  exact ⟨Z,Window.extend w ((t.mono sub).trans q) d e l r⟩

end
end Voronoi.HeightPaths
