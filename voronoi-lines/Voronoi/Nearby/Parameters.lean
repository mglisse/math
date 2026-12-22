import Voronoi.Nearby.Scene
import Voronoi.Short.All

/-!
# Scales for the two orders
-/

namespace Voronoi.Nearby

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {α β ι κ : Type} {n m k b q : ℕ}
variable {f g : ℕ → ℕ} {S : Sample R3 χ} {G : TestGraph S q} {N : R3}
variable {K H ξ C c η δ M R : ℝ} {D : ℕ}
variable {τ ε B D₀ : ℝ} {u v X Y U V : R3} {i j : Finset S.label} {x y : S.label}
variable {A J c₁ c₂ ρ ζ γ θ : ℝ} {a s l : Finset S.label}
variable {P : Angles χ} {F : Finset (Finset S.label)}

/-- B controls a common viewing direction, c bounds horizontal
excursions, K is a height gap, and M is a diameter gap. -/
structure Tuning (P : Angles χ) (A H B K c M γ ρ : ℝ) : Prop where
  pa : 0 < A
  enclose : 2*cone A + 1 ≤ B
  high : 4*spanC B ≤ H
  cap : 2*spanC B ≤ (P.atQ 0).δ*H
  gap : 20100 ≤ K
  enough : 2080*(3*(spanC B)^2)^2 ≤ (P.atQ 0).δ^2*K
  pc : 0 < c
  tiny : c ≤ 1/100
  pos : 0 < ρ
  low : ρ ≤ 1
  close : (1+201*(4*K)*reach (8*(4*K)) A)*ρ ≤ c/2
  large : 20100 ≤ M
  jump : 20100 ≤ ρ*M
  pg : 0 < γ
  small : 100*M*γ ≤ 1
  scale : M*γ ≤ ρ

theorem tune (V : Motion χ) (P : Angles χ) (pa : 0 < A) :
    ∃ H B K c M γ ρ, Tuning P A H B K c M γ ρ ∧
      Feasible (χ:=χ) 0 (fun _ => HeightBand (spanC B) H c γ) := by
  letI := Exposure.geometry χ
  let B := 2*cone A+1
  let C := spanC B
  have big : 201 ≤ C := span_big (by unfold B; have p := cone_pos pa; positivity)
  obtain ⟨c,g,H₀,pc,tiny,pg,_,leaf⟩ := height_stage V P C big
  let p := P.atQ 0
  let H := max H₀ (max (4*C) (2*C/p.δ))
  have ge : max (4*C) (2*C/p.δ) ≤ H := le_max_right _ _
  let K := max 20100 (2080*(3*C^2)^2/p.δ^2)
  have gap : 20100 ≤ K := le_max_left _ _
  have kp : 0 < K := by linarith only [gap]
  let L := 1+201*(4*K)*reach (8*(4*K)) A
  have lp : 0 < L := by
    have r := reach_pos (by positivity : 0 < 8*(4*K)) pa
    unfold L
    positivity
  let ρ := min 1 (c/2/L)
  have pr : 0 < ρ := by unfold ρ; positivity
  have low : ρ ≤ 1 := min_le_left _ _
  let M := 20100/ρ
  have mp : 0 < M := by unfold M; positivity
  let γ := min g (min (1/(100*M)) (ρ/M))
  have d : min (1/(100*M)) (ρ/M) ≥ γ := min_le_right _ _
  refine ⟨H,B,K,c,M,γ,ρ,⟨pa,le_rfl,(le_max_left _ _).trans ge,
    (div_le_iff₀' p.pos).mp ((le_max_right _ _).trans ge),gap,
    (div_le_iff₀' (pow_pos p.pos 2)).mp (le_max_right _ _),pc,tiny,pr,low,
    (le_div_iff₀' lp).mp (min_le_right _ _),?_,?_,by unfold γ; positivity,
    (le_div_iff₀' (by positivity : 0 < 100*M)).mp (d.trans (min_le_left _ _)),
    (le_div_iff₀' mp).mp (d.trans (min_le_right _ _))⟩,?_⟩
  · exact (le_div_iff₀ pr).mpr (by linarith only [low])
  · exact (mul_div_cancel₀ _ pr.ne').symm.le
  · refine (leaf H (le_max_left _ _)).mono ?_
    rintro _ S ⟨sm,foot,z⟩
    refine ⟨sm,?_,z⟩
    intro i hi
    obtain ⟨x,hx,w⟩ := foot i hi
    exact ⟨x,hx,w.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (S.positive_d i hi).le)⟩

namespace Tuning

variable (p : Tuning P A H B K c M γ ρ)
include p

theorem one : 1 ≤ B := by linarith only [p.enclose,cone_pos p.pa]
theorem pb : 0 ≤ B := le_trans zero_le_one p.one
theorem big : 201 ≤ spanC B := span_big p.pb
theorem wide : 2*spanC B ≤ H := by linarith only [p.high,p.big]
theorem pk : 0 < K := by linarith only [p.gap]
theorem pm : 0 < M := by linarith only [p.large]
theorem cut : 100*20100*γ ≤ 1 := by
  linarith only [p.small,mul_le_mul_of_nonneg_right p.large p.pg.le]
theorem short : γ ≤ ρ := by
  linarith only [p.scale,mul_le_mul_of_nonneg_right p.large p.pg.le,p.pg]

end Tuning

end
end Voronoi.Nearby
