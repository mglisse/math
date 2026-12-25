import Voronoi.EqualBoxes.Scale

/-!
# Uniform requirements for the one-band diameter argument
-/

namespace Voronoi.EqualBoxes

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys TurnKeys GraphCopies PlaneCopies Tier RadialKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {K G D A c M H R : ℝ}
variable {U N O P Q : R3} {σ : Bool → Bool}
variable {I I' : Finset S.label} {l l' : S.label}
variable {p : Finset S.label → R3 × ℝ} {w : Finset S.label → ℝ}
variable {B η ε C : ℝ}
variable {D₀ : DiameterRows.Scheme d} {F₀ : Finset (Finset S.label)}

def floor (D₀ : DiameterRows.Scheme d) := 1000000*PoleRows.bound D₀.M

theorem floor_pos (D₀ : DiameterRows.Scheme d) : 1 ≤ floor D₀ := by
  unfold floor PoleRows.bound
  linarith only [D₀.reset.size.large]

structure Tall (D₀ : DiameterRows.Scheme d) (S : Sample R3 (some d)) : Prop where
  high : ∀ i ∈ S.M, floor D₀*S.d i ≤ S.r i
  common : Breadth.Common S D₀.c
  bands : Breadth.BandGap 4 S

namespace Tall
variable (v : Tall D₀ S)
include v

theorem sub (b : F₀ ⊆ S.M) : Tall D₀ (S.within F₀ b) :=
  ⟨fun _ m => v.high _ (b m),fun _ m _ f _ n => v.common _ (b m) _ f _ (b n),
    fun _ m _ n => v.bands _ (b m) _ (b n)⟩

theorem scaled (O : R3) (p₀ : 0 < D) : Breadth.Common (S.inUnits O p₀) D₀.c := by
  intro i m x a j l y b
  rw [normal_units,normal_units]
  exact v.common _ m _ a _ l _ b

theorem above (m : I ∈ S.M) (p₀ : 0 < D) (u : D ≤ S.d I) :
    floor D₀ ≤ S.r I/D := by
  rw [le_div_iff₀ p₀]
  exact (mul_le_mul_of_nonneg_left u (zero_le_one.trans (floor_pos D₀))).trans (v.high _ m)

end Tall

end
end Voronoi.EqualBoxes
