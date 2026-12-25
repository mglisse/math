import Voronoi.CenterSlice.Station

/-!
# A rising path fills a straight interval in a single center slice
-/

namespace Voronoi.CenterSlice

open Finset Exponent Exponent.Mixed
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {A : α → Site E} {B : β → Site E}
variable {i k : α} {j l : β} {f : Frame E}
variable {X Y P Q U N O : E} {t u s h a b c H : ℝ} {D : Site E}

open Voronoi.Log

theorem travel {P : Set E} (p : Climb P (fun z => inner ℝ z N) X Y)
    (w : ∀ Z ∈ P, Top A B i Z) (height : H ≤ inner ℝ X N)
    (low : ∀ Z ∈ P, inner ℝ ((A i).foot Z) U = s → inner ℝ ((A i).foot Z) N < H)
    (dir : inner ℝ (A i).u U ≠ 0)
    (l : inner ℝ ((A i).foot X) U ≤ s) (r : s ≤ inner ℝ ((A i).foot Y) U) :
    ∃ Z, inner ℝ Z N = H ∧ Supports A B i Z (locate (A i) U s) := by
  obtain ⟨q,h,g⟩ := p
  let f (z : unitInterval) := inner ℝ ((A i).foot (q z)) U
  have cont : Continuous f := by
    unfold f Site.foot Site.atStation Site.station
    fun_prop
  have mem : s ∈ Set.Icc (f 0) (f 1) := by simpa [f] using And.intro l r
  obtain ⟨t,_,e⟩ := intermediate_value_Icc (show (0:unitInterval) ≤ 1 from zero_le_one) cont.continuousOn mem
  have d : H ≤ inner ℝ (q t) N := by
    have d := g (show (0:unitInterval) ≤ t from t.2.1)
    simp only [Function.comp_apply,Path.source] at d
    exact height.trans d
  change inner ℝ ((A i).foot (q t)) U = s at e
  rw [←e,location _ dir]
  exact (w _ (h t)).lower (low _ (h t) e) d

structure Track (A : α → Site E) (B : β → Site E) (i : α) (f : Frame E)
    (X : E) (b H : ℝ) : Prop where
  direction : inner ℝ (A i).u f.e ≠ 0
  stop : inner ℝ ((A i).foot X) f.e ≤ b
  available : ∀ s ∈ Set.Icc (inner ℝ ((A i).foot X) f.e) b,
    ∃ Z, inner ℝ Z f.N = H ∧ Supports A B i Z (locate (A i) f.e s)

end
end Voronoi.CenterSlice
