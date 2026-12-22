import Voronoi.Ribbon.Body

/-!
# Matching offsets by a bounded partition before the origin is known
-/

namespace Voronoi.Ribbon

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R ρ κ : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {z : Finset S.label → R3} {g : Finset S.label → Finset S.label}
variable {f : ℕ → ℕ} {w : Finset S.label → ℝ}

theorem projected (eu : ‖U‖ = 1) (en : ‖N‖ = 1) (X : R3) :
    ‖Height.h U X-Height.h N X‖ ≤ 2*‖U-N‖*‖X‖ := by
  have t := norm_add_le (Height.z U X • (N-U)) ((Height.z N X-Height.z U X) • N)
  have e : Height.h U X-Height.h N X =
      Height.z U X • (N-U)+(Height.z N X-Height.z U X) • N := by
    rw [Height.horizontal,Height.horizontal,smul_sub,sub_smul]
    abel
  rw [← e,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,en,mul_one] at t
  have z : |Height.z N X-Height.z U X| ≤ ‖N-U‖*‖X‖ := by
    rw [Height.alt,Height.alt,← inner_sub_left]
    exact abs_real_inner_le_norm _ _
  rw [norm_sub_rev U N]
  linarith only [t,z,mul_le_mul_of_nonneg_right (Height.z_bound eu X) (norm_nonneg (N-U))]

def point (S : Sample R3 χ) (N Z : R3) (i : Finset S.label) (x : S.label) :=
  Height.h N (S.Q i x-Z)

namespace Body
variable (p : Body P S N Z c ε M θ h)
include p

theorem point_bound (m : i ∈ S.M) (l : x ∈ i) : ‖point S N Z i x‖ ≤ h := by
  unfold point
  linarith only [perpendicular (N:=N) p.pt (S.Q i x) Z,p.box _ m _ l,p.ph]

theorem origin (m : i ∈ S.M) (l : x ∈ i) :
    4*θ*dist (stretch N θ 0) (stretch N θ (Z-S.Q i x)) ≤ h := by
  have e := translate (N:=N) p.pt (S.Q i x) Z (S.Q i x)
  rw [sub_self] at e
  rw [e]
  exact p.box _ m _ l

theorem error (m : i ∈ S.M) (l : x ∈ i) (s : ‖S.Q i x‖ ≤ 201*S.d i) :
    ‖(S.L x).p - Height.h N (S.Q i x)‖ ≤ c*h/1000 := by
  have v := projected (S.L x).unit p.e (S.Q i x)
  change ‖Height.h (S.L x).u ((S.L x).foot (S.X i))-Height.h N (S.Q i x)‖ ≤ _ at v
  rw [offset] at v
  linarith only [v,p.narrow _ m,mul_le_mul (p.close m l) s (norm_nonneg _) p.pt.le,
    mul_pos p.tune.pc p.ph]

theorem nearby (m : i ∈ S.M) (n : j ∈ S.M) (l : x ∈ i) (r : u ∈ j)
    (sx : ‖S.Q i x‖ ≤ 201*S.d i) (su : ‖S.Q j u‖ ≤ 201*S.d j)
    (e : ‖point S N Z i x-point S N Z j u‖ ≤ c*h/100) : Bundle.close S c h x u := by
  unfold point at e
  rw [map_sub,map_sub,sub_sub_sub_cancel_right] at e
  unfold Bundle.close
  rw [norm_sub_rev]
  have low := p.error n r su
  rw [norm_sub_rev] at low
  linarith only [norm_sub_le_norm_sub_add_norm_sub (S.L x).p (Height.h N (S.Q i x)) (S.L u).p,
    norm_sub_le_norm_sub_add_norm_sub (Height.h N (S.Q i x)) (Height.h N (S.Q j u)) (S.L u).p,
    p.error m l sx,low,e,mul_pos p.tune.pc p.ph]

end Body

theorem point_shift (S : Sample R3 χ) (N Z O : R3) (i : Finset S.label) (x : S.label) :
    point (S.inUnits O one_pos) N (Z-O) i x = point S N Z i x := by
  rw [point,translated_foot,sub_sub_sub_cancel_right,point]

end
end Voronoi.Ribbon

