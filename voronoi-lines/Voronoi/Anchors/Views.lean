import Voronoi.Anchors.Selection

/-!
# Views of the centers from the common origin
-/

namespace Voronoi.Anchors

open Finset Exponent Exponent.Count Nearest Budget Orders Short Polar
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {k m n h D r q l : ℕ} {K R H c C δ M ε s η : ℝ} {N : R3}
variable {L B : ℝ} {a : Finset S.label → ℝ}

open Height

def view (S : Sample R3 χ) (i : Finset S.label) := Frame.direction (S.X i)

structure Base (ε H : ℝ) (S : Sample R3 χ) : Prop where
  mark : Tiny ε S
  diam : SmallDiameter H S
  small : ε ≤ 1
  large : 4 ≤ H

namespace Base

variable (b : Base ε H S)
include b

theorem sub {U} (h : U ⊆ S.M) : Base ε H (S.within U h) :=
  ⟨b.mark.sub h,b.diam.sub h,b.small,b.large⟩

theorem length (hi : i ∈ S.M) : |‖S.X i‖ - S.r i| ≤ 2*S.d i := by
  obtain ⟨x,hx,_⟩ := Sample.far hi
  have e : ‖S.X i - S.Q i x‖ = S.r i := (S.s.mark _ hi).radius x hx
  have a := abs_norm_sub_norm_le (S.X i) (S.X i-S.Q i x)
  rw [e,sub_sub_cancel] at a
  exact a.trans (b.mark.bound b.small hi hx)

theorem pos (hi : i ∈ S.M) : 0 < ‖S.X i‖ := by
  linarith only [mul_le_mul_of_nonneg_right b.large (S.positive_d i hi).le,
    (abs_le.mp (b.length hi)).1,b.diam.2 i hi,S.positive_d i hi]

theorem unit (hi : i ∈ S.M) : ‖view S i‖ = 1 := Frame.dir_unit (b.pos hi)

theorem chord (hi : i ∈ S.M) (N : R3) :
    ‖S.X i - ‖S.X i‖ • N‖ = ‖S.X i‖ * dist (view S i) N := by
  have e := norm_smul ‖S.X i‖ (view S i - N)
  rw [smul_sub,show ‖S.X i‖ • view S i = S.X i from (Frame.dir_eq (b.pos hi)).symm,
    Real.norm_of_nonneg (b.pos hi).le] at e
  rwa [dist_eq_norm]

end Base

structure Scene (δ ε H : ℝ) (N : R3) (S : Sample R3 χ) : Prop extends Base ε H S where
  vertical : ‖N‖ = 1
  tiny : δ ≤ 1
  near : ∀ i ∈ S.M, dist (view S i) N ≤ δ/2

namespace Scene

variable (d : Scene δ ε H N S)
include d

theorem sub {U} (h : U ⊆ S.M) : Scene δ ε H N (S.within U h) :=
  ⟨d.toBase.sub h,d.vertical,d.tiny,fun _ hi => d.near _ (h hi)⟩

theorem close (hi : i ∈ S.M) : ‖S.X i - ‖S.X i‖ • N‖ ≤ ‖S.X i‖/2 := by
  rw [d.toBase.chord hi]
  linarith only [mul_le_mul_of_nonneg_left (d.near _ hi) (d.pos hi).le,
    mul_le_mul_of_nonneg_left d.tiny (d.pos hi).le]

theorem level (hi : i ∈ S.M) : ‖S.X i‖/2 ≤ S.Z N i ∧ S.Z N i ≤ ‖S.X i‖ := by
  have a := (Grouping.offset_height d.vertical _ _).trans (d.close hi)
  exact ⟨by unfold Sample.Z; linarith only [(abs_le.mp a).1],
    (le_abs_self _).trans (z_bound d.vertical _)⟩

theorem alt (hi : i ∈ S.M) : 0 < S.Z N i :=
  (half_pos (d.pos hi)).trans_le (d.level hi).1

theorem upper (hi : i ∈ S.M) : ‖S.W N i‖ ≤ ‖S.X i‖ * dist (view S i) N :=
  (Grouping.offset_horizontal d.vertical _ _).trans_eq (d.toBase.chord hi N)

theorem lower (hi : i ∈ S.M) : ‖S.X i‖ * dist (view S i) N ≤ 2*‖S.W N i‖ := by
  rw [← d.toBase.chord hi N]
  exact Grouping.horizontal_lower d.vertical (d.pos hi) rfl (by linarith only [d.close hi,d.pos hi])

theorem angle (hi : i ∈ S.M) :
    dist (view S i) N / 2 ≤ β S N i ∧ β S N i ≤ 2*dist (view S i) N := by
  rw [Sample.beta,le_div_iff₀ (d.alt hi),div_le_iff₀ (d.alt hi)]
  have p := dist_nonneg (x:=view S i) (y:=N)
  constructor
  · linarith only [d.lower hi,mul_le_mul_of_nonneg_right (d.level hi).2 p]
  · linarith only [d.upper hi,mul_le_mul_of_nonneg_right (d.level hi).1 p]

theorem cap (hi : i ∈ S.M) : β S N i ≤ δ := by
  linarith only [(d.angle hi).2,d.near _ hi]

end Scene

end
end Voronoi.Anchors
