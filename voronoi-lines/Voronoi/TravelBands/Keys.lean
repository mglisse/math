import Voronoi.TravelNet.Collect

/-!
# A spatial position scaled by a common radius
-/

namespace Voronoi.TravelBands

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Travel ChordSpeed Synchrony OffsetWalks Opposed
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {F : S.label → S.label → Prop}
variable {U : R3} {b n m q h : ℕ} {T A : ℝ} {a : Bool} {σ : Bool → Bool}
variable {x y : S.label} {I J : Finset S.label} {e f : Edges F}
variable {i j : Fin n} {R : Ribbon.Rows S F n}
variable {B : ℕ} {k : Edges F} {V : Motion χ} {s : Fin b → Fin n}
variable {L H : Fin b → ℝ}

def origin (S : Sample R3 χ) {F : S.label → S.label → Prop} (R : Ribbon.Rows S F n)
    (i : Fin n) (e : Edges F) := spot S R i e false

def scaleAt (S : Sample R3 χ) {F : S.label → S.label → Prop} (R : Ribbon.Rows S F n)
    (i : Fin n) (A : ℝ) (e : Edges F) := A*Opposed.rate S R i e

theorem data (p : Board S T U σ F R) (h : 0 < i.val) (l : i.val+2 ≤ j.val)
    (pa : 0 < A) (v : ∀ f, S.r (R j f) ≤ A) :
    TravelNet.Data (origin S R i) (scaleAt S R i A) := by
  refine ⟨fun e => mul_pos pa (p.positive h e),?_,?_⟩
  · intro x e f u w
    obtain ⟨a,y,z⟩ := p.rows.same u w
    unfold scaleAt
    rw [mul_left_comm (128:ℝ)]
    exact mul_le_mul_of_nonneg_left (p.compare h l (y.trans z.symm)) pa.le
  intro x e f u w
  obtain ⟨a,y,z⟩ := p.rows.same u w
  exact p.origins h l (y.trans z.symm) (v f)

theorem speed_le (pa : 0 < A) (v : TravelNet.Same (origin S R i) (scaleAt S R i A) k e) :
    Opposed.rate S R i k ≤ Opposed.rate S R i e ∧
      Opposed.rate S R i e ≤ 2*Opposed.rate S R i k := by
  have t := v.hi
  unfold scaleAt at t
  rw [mul_left_comm (2:ℝ)] at t
  exact ⟨le_of_mul_le_mul_left v.lo pa,le_of_mul_le_mul_left t pa⟩

end
end Voronoi.TravelBands
