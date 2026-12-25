import Voronoi.NearAxes.Motion

/-!
# The direction convention works on all active labels
-/

namespace Voronoi.NearAxes

open Finset Exponent Exponent.Count Exponent.Nearest Angular Height ContactOrder ShiftAngles
open scoped Classical
noncomputable section

variable {d n q m b : ℕ} {S : Sample R3 (some d)}
variable {i j k : Finset S.label} {x y u v : S.label}
variable {c t r A C : ℝ} {X V B O : R3} {f : Frame R3} {o : Bool}
variable {p : Polar.Parameters R3 q} {w : S.label → Bool}

variable {F : S.label → S.label → Prop} {U W : Fin b → ℝ}
open Ribbon (Edges Rows)
open AngularScale (live)

theorem sign {D : Site R3} {s : ℝ} (t : Small f D.rev p.ε s)
    (close : ‖B-f.e‖ ≤ 1/4) (facing : 0 ≤ inner ℝ D.u B) : False := by
  have a := abs_real_inner_le_norm D.u (B-f.e)
  rw [inner_sub_right,D.unit,one_mul] at a
  have u := abs_real_inner_le_norm (D.rev.u-f.e) f.e
  rw [inner_sub_left,f.ee,f.norme,mul_one] at u
  change |inner ℝ (-D.u) f.e-1| ≤ _ at u
  rw [inner_neg_left] at u
  linarith only [(abs_le.mp u).1,(abs_le.mp a).2,t.near,p.tiny,close,facing]

theorem sees_front {s k : Fin b} {i j : Finset S.label}
    (seq : Polar.Intervals p U W) (lt : s < k)
    (s₀ : Polar.Window (here S O).L f p (U s) (W s) x y ((here S O).X i))
    (s₁ : Polar.Window (here S O).L f p (U k) (W k) x y ((here S O).X j))
    (close : ‖B-f.e‖ ≤ 1/4)
    (facing : 0 ≤ inner ℝ (chooseDir S.L w x).u B) :
    0 < inner ℝ (chooseDir S.L w x).u f.e := by
  let D := axesAt (Exposure.start S) O w x
  by_contra! h
  have low : 0 ≤ inner ℝ D.rev.u f.e := by
    change 0 ≤ inner ℝ (-(chooseDir S.L w x).u) f.e
    rwa [inner_neg_left,neg_nonneg]
  exact sign (Polar.Window.close seq lt s₀ s₁ (ShiftAngles.same (Exposure.start S) O w x).reverse low)
    close facing

theorem front {s k : Fin b} (seq : Polar.Intervals p U W) (lt : s < k)
    (row : Rows S F b)
    (windows : ∀ t e, Sectors.Sight (here S O) p f (U t) (W t) (row t e) e.val.1 e.val.2)
    (close : ‖B-f.e‖ ≤ 1/4) (facing : ∀ x, 0 ≤ inner ℝ (chooseDir S.L w x).u B)
    (hx : live F x) : 0 < inner ℝ (chooseDir S.L w x).u f.e := by
  obtain ⟨y,h|h⟩ := hx
  · let e : Edges S F := ⟨(x,y),h⟩
    exact sees_front seq lt (windows s e).window (windows k e).window close (facing x)
  let e : Edges S F := ⟨(y,x),h⟩
  exact sees_front seq lt (LocalFrames.flip (windows s e).window)
    (LocalFrames.flip (windows k e).window) close (facing x)

end
end Voronoi.NearAxes
