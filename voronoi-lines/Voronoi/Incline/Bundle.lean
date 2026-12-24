import Voronoi.Incline.Observation
import Voronoi.Incline.Section

/-!
# A bundle at a fixed angular scale
-/

namespace Voronoi.Incline

open Finset Exponent Departure
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j k : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f g : Frame R3} {L S : ι → Site R3} {Z : ι → R3} {h : Site R3}
variable {n m q l : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {s t x y r w A H K B D U R M ε δ θ η ρ σ α β τ γ : ℝ}
variable {X Y O Q N T W p u v z : R3}
variable {C : Gauge} {k₀ : Fin n}

/-- The last observation has angle at least U. The first is
close enough to N to put the axis exactly on its winning line. -/
structure Bundle (C : Gauge) (V : Finset ι) (L : ι → Site R3) (f : Frame R3)
    (H U : ℝ) : Prop where
  pos : 0 < H
  top : H ≤ U
  spread : ∀ ⦃i⦄, i ∈ V → U * ‖(L i).u-f.e‖ ≤ 40*C.ε*H
  tilt : ∀ ⦃i⦄, i ∈ V → |inner ℝ (L i).u f.N| ≤ 100*C.ε*H

def spreadLimit (C : Gauge) (H U : ℝ) := 40*C.ε*H/U

theorem margin (C : Gauge) : 1000000000000000000000000*C.ε ≤ accuracy :=
  by linarith only [C.small,C.pos]

theorem tiny_angle (C : Gauge) : 100000*C.ε ≤ 1 := by
  have v := Departure.tiny
  unfold Departure.tol at v
  linarith only [v,C.small,C.pos]

namespace Bundle
variable (B₀ : Bundle C V L f H U)
include B₀

theorem upper : 0 < U := B₀.pos.trans_le B₀.top

theorem positive : 0 < spreadLimit C H U :=
  div_pos (mul_pos (mul_pos (by norm_num) C.pos) B₀.pos) B₀.upper

theorem maxSpread : spreadLimit C H U ≤ 40*C.ε := by
  rw [spreadLimit,div_le_iff₀ B₀.upper]
  exact mul_le_mul_of_nonneg_left B₀.top (by have := C.pos; positivity)

theorem cap (mi : i ∈ V) : ‖(L i).u-f.e‖ ≤ spreadLimit C H U := by
  rw [spreadLimit,le_div_iff₀ B₀.upper,mul_comm]
  exact B₀.spread mi

theorem half (mi : i ∈ V) : ‖(L i).u-f.e‖ ≤ 1/2 :=
  ((B₀.cap mi).trans B₀.maxSpread).trans (by linarith only [tiny_angle C,C.pos])

theorem allowance (small : H ≤ t) (high : t ≤ U) :
    1 ≤ t/H ∧ spreadLimit C H U * (t/H) ≤ accuracy ∧
    ∀ ⦃i⦄, i ∈ V → |inner ℝ (L i).u f.N| * (t/H) ≤ accuracy*t := by
  have pt := B₀.pos.trans_le small
  refine ⟨(one_le_div B₀.pos).mpr small,?_,?_⟩
  · rw [← mul_div_assoc,div_le_iff₀ B₀.pos]
    have w := mul_le_mul_of_nonneg_left high B₀.positive.le
    rw [spreadLimit,div_mul_cancel₀ _ B₀.upper.ne'] at w
    exact w.trans (mul_le_mul_of_nonneg_right (by linarith only [C.small,C.pos]) B₀.pos.le)
  intro i mi
  rw [← mul_div_assoc,div_le_iff₀ B₀.pos]
  linarith only [mul_le_mul_of_nonneg_right (B₀.tilt mi) pt.le,
    mul_le_mul_of_nonneg_right (by linarith only [C.pos,C.small] : 100*C.ε ≤ accuracy)
      (mul_pos B₀.pos pt).le]

theorem opposite : Bundle C V L (Incline.opposite f) H U :=
  ⟨B₀.pos,B₀.top,B₀.spread,B₀.tilt⟩

end Bundle

end
end Voronoi.Incline
