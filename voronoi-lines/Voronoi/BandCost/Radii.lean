import Voronoi.BandCost.Widen
import Voronoi.RadiusBand.Samples

/-!
# A bounded ratio of radii and the low part of a diameter band
-/

namespace Voronoi.BandCost

open Finset Exponent Exponent.Count Exponent.Nearest Tier
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {α : Type}
variable {μ : Basis} {n m k j : ℕ} {R K H D : ℝ} {a f g : ℕ → ℕ}
variable {Q U W : Sample R3 χ → Prop}

theorem radii (χ : Option ℕ) (R : ℝ) :
    Guard.Bound (χ:=χ) (fun S => ∀ i ∈ S.M, ∀ j ∈ S.M, S.r j ≤ R*S.r i)
      (Rate .height 1) := by
  obtain ⟨f,u,a⟩ := RadiusBand.samples χ
  have b : Guard.Bound (χ:=χ) (fun S => OneBand S.M S.r) (Rate .height 1) := by
    refine ⟨f,u,?_⟩
    rintro S ⟨_,p,z⟩
    exact a S p z
  exact widen b R (fun S r => ⟨S.r,S.positive_r,r,fun _ _ h => h⟩)

theorem low (χ : Option ℕ) (h : 1 ≤ H) :
    Guard.Bound (χ:=χ) (fun S => ∀ i ∈ S.M, 1 ≤ S.d i ∧ S.r i ≤ H)
      (Rate .height 1) := by
  obtain ⟨f,u,a⟩ := radii χ (2*H)
  refine ⟨f,u,?_⟩
  intro S w
  apply a S
  intro i m j l
  have e : S.d i ≤ 2*S.r i := (S.s.mark _ m).cap
  linarith only [(w _ l).2,mul_le_mul_of_nonneg_left ((w _ m).1.trans e) (zero_le_one.trans h)]

end
end Voronoi.BandCost
