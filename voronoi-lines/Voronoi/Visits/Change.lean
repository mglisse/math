import Voronoi.Visits.Count
import Voronoi.Returns.Separation

/-!
# The transverse separation of a pair measured at a nearby point
-/

namespace Voronoi.Visits

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {α : Type} {S : Sample R3 χ} {i j T U : Finset S.label} {x y : S.label}
variable {e : S.label × S.label} {k n b D m : ℕ} {u v : ℕ → ℕ}
variable {X Y Z : R3} {d h r c σ K A B H : ℝ} {a : ℤ}

variable {A₁ A₂ : Site R3}

def pair (A B : Site R3) (X : R3) :=
  max ‖A.residual (B.foot X)‖ ‖B.residual (A.foot X)‖

theorem shift (A B : Site R3) (X Y : R3) :
    ‖A.residual (B.foot X)‖ ≤
      Bundle.gap A.u B.u * dist (B.foot X) (B.foot Y) + ‖A.residual (B.foot Y)‖ := by
  let D := A.face B.u
  have eq : ‖D.u-B.u‖ ≤ Bundle.gap A.u B.u := (Bundle.face_gap A B.unit).le
  have h := Returns.move (X:=Y) (d:=‖D.residual (B.foot Y)‖) B D eq le_rfl (B.foot X)
  have f : B.residual (B.foot X) = 0 := by simp [Site.residual,Site.foot]
  rw [f,norm_zero,zero_add,← dist_eq_norm] at h
  simpa only [D,Site.residual,(A.face_same B.u).foot] using h

theorem change (A B : Site R3) (X Y : R3)
    (x : dist (A.foot X) (A.foot Y) ≤ r)
    (y : dist (B.foot X) (B.foot Y) ≤ r) :
    pair A B X ≤ Bundle.gap A.u B.u * r + pair A B Y := by
  have same : Bundle.gap B.u A.u = Bundle.gap A.u B.u :=
    Bundle.gap_change B.unit A.unit A.unit B.unit (by rw [real_inner_comm])
  refine max_le ((shift A B X Y).trans (add_le_add
    (mul_le_mul_of_nonneg_left y (Bundle.gap_nonneg _ _)) (le_max_left _ _))) ?_
  have h := shift B A X Y
  rw [same] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left x (Bundle.gap_nonneg _ _))
    (le_max_right _ _))

theorem closer (A : Site R3) (Z X : R3) : dist (A.foot Z) (A.foot X) ≤ dist Z (A.foot X) := by
  rw [dist_eq_norm,dist_eq_norm]
  have e : A.foot Z - A.foot X = (A.station Z-A.station X) • A.u := by
    rw [sub_smul,Site.foot,Site.foot,Site.atStation,Site.atStation]
    abel
  rw [e,norm_smul,A.unit,mul_one,Real.norm_eq_abs]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs,Site.foot,A.distance_decomposition,← A.distance]
  nlinarith only [sq_nonneg ‖A.residual Z‖]

theorem compare (x : dist Z (A₁.foot X) ≤ r) (y : dist Z (A₂.foot X) ≤ r)
    (small : 2*Bundle.gap A₁.u A₂.u*r ≤ pair A₁ A₂ X) :
    pair A₁ A₂ X ≤ 2*pair A₁ A₂ Z ∧ pair A₁ A₂ Z ≤ 2*pair A₁ A₂ X := by
  have p := (closer A₁ _ _).trans x
  have q := (closer A₂ _ _).trans y
  have u := change A₁ A₂ _ _ p q
  rw [dist_comm] at p q
  have v := change A₁ A₂ _ _ p q
  constructor
  · linarith only [v,small]
  · have g : 0 ≤ pair A₁ A₂ X := le_trans (norm_nonneg _) (le_max_left _ _)
    linarith only [g,u,small]

end
end Voronoi.Visits
