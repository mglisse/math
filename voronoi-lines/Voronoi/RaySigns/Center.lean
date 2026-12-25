import Voronoi.RaySigns.Segment

/-!
# Reading a central sign at any measured point
-/

namespace Voronoi.RaySigns

open Finset Exponent Exponent.Count Exponent.Nearest Angular AngularScale
open scoped Classical
noncomputable section

variable {E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m n q B : ℕ} {a b c d i j h l y z : α} {F G : α → α → Prop}
variable {V : Finset α} {left : α → Prop} {L : α → Site E} {f : Frame E}
variable {ε K θ r x t s A C : ℝ} {X Y v : E} {p : Polar.Parameters E q}

theorem central (ne : v ≠ 0) (near : |inner ℝ v f.e| ≤ ‖v‖/4)
    (st : ∀ t ∈ Set.Icc (A/2) (p.L*C), f.Stable v t)
    (pA : 0 < A) (w : Polar.Window L f p A C a b X) :
    0 ≤ inner ℝ v X ↔ 0 < inner ℝ v (f.V (4*(A/2)) 0) := by
  obtain ⟨reading,⟨low,high⟩,ray⟩ := w
  obtain ⟨r,t,x,e⟩ := reading.patch (by linarith only [p.small]) ray
  have length := mul_le_mul_of_nonneg_right p.extend (reading.pos.trans_le high).le
  have upper := reading.cap.trans p.small
  have lower : A/2 ≤ t := (by linarith only [low,e.low])
  have within : t ≤ p.L*C := by linarith only [length,high,e.high,reading.pos]
  have hθ : 4*(A/2) ∈ Set.Icc (A/2) (p.L*C) :=
    ⟨by linarith only [pA],by linarith only [length,high,low,pA]⟩
  have small : |x| ≤ t/2 := by
    linarith only [e.strip,e.low,mul_le_mul_of_nonneg_right p.small reading.pos.le,reading.pos]
  rw [e.atQuery,real_inner_smul_right,mul_nonneg_iff_of_pos_left e.pos]
  exact sign ne near st (half_pos pA) hθ ⟨lower,within⟩
    (by linarith only [upper,low]) (by linarith only [upper,e.high]) small

end
end Voronoi.RaySigns
