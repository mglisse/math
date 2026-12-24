import Voronoi.Chords.Plan

/-!
# Choosing the constants before the family of lines
-/

namespace Voronoi.Chords

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle Copies
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N T X Y U V W O : R3} {a b d m r s c θ τ ε δ σ h t A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}

theorem init_sizes (p : 0 < c) (m : c ≤ 1) :
    ∃ B A K, Sizes c B A ∧ 400000000 ≤ c^2*K ∧ 50000000000000000*B ≤ c^5*K := by
  let B := max 1 (1000000000000000/c^3)
  let A := 10000000*B/c
  let K := max (400000000/c^2) (50000000000000000*B/c^5)
  refine ⟨B,A,K,⟨p,m,le_max_left _ _,?_,?_⟩,?_,?_⟩
  · rw [mul_comm (c^3),← div_le_iff₀ (pow_pos p 3)]
    exact le_max_right _ _
  · unfold A
    rw [mul_div_cancel₀ _ p.ne']
  · rw [mul_comm (c^2),← div_le_iff₀ (pow_pos p 2)]
    exact le_max_left _ _
  rw [mul_comm (c^5),← div_le_iff₀ (pow_pos p 5)]
  exact le_max_right _ _

open Filter in
theorem init_steps (P : Angles χ) (a : Sizes c B A) (l : 400000000 ≤ c^2*K)
    (u : 50000000000000000*B ≤ c^5*K) :
    ∃ R, Room c (P.atQ 0).δ B A K R ∧ request (c/400) (P.atQ 0).K ≤ R ∧
      Rise (c/2) (P.atQ 0).δ (P.atQ 0).K R ∧ margin (P.atQ 0).K ≤ R*base c^8 := by
  have p := a.pc
  have d := (P.atQ 0).pos
  have k : 0 < (P.atQ 0).K := by linarith only [(P.atQ 0).large]
  have z : 0 < base c := by unfold base; positivity
  obtain ⟨r,h⟩ := rise (half_pos p) d k
  apply Eventually.exists (f:=atTop)
  filter_upwards [eventually_ge_atTop r,eventually_ge_atTop (request (c/400) (P.atQ 0).K),
    eventually_ge_atTop (10000000000000000000000000000000000000000*A/c^10),
    eventually_ge_atTop (1000000/((P.atQ 0).δ*(c/2)^2)),
    eventually_ge_atTop (margin (P.atQ 0).K/base c^8)] with R m t w e g
  have b := mul_le_mul_of_nonneg_left m (sq_nonneg (c/2))
  refine ⟨⟨⟨a,l,u,?_⟩,d,(P.atQ 0).small,?_⟩,t,
    ⟨d,k,h.one.trans m,h.step.trans b,h.jump.trans b⟩,(div_le_iff₀ (pow_pos z 8)).mp g⟩
  · rw [mul_comm (c^10)]
    exact (div_le_iff₀ (pow_pos p 10)).mp w
  rw [mul_comm _ R]
  exact (div_le_iff₀ (mul_pos d (pow_pos (half_pos p) 2))).mp e

theorem parameters (P : Angles χ) (p : 0 < c) (m : c ≤ 1/4) :
    ∃ B A K R, Nonempty (Parameters P c B A K R) := by
  obtain ⟨B,A,K,a,l,u⟩ := init_sizes p (by linarith only [m])
  obtain ⟨R,r,f,g,e⟩ := init_steps P a l u
  obtain ⟨n,b⟩ := Spatial.packing (R3 × R3) (20000/c+1)
  obtain ⟨ns,s⟩ := Spatial.packing ℝ (Real.log (slopeFactor c K) / Real.log 2 + 1)
  obtain ⟨nw,w⟩ := Spatial.packing ℝ (Real.log (widthFactor c B K) / Real.log 2 + 1)
  obtain ⟨na,x,v⟩ := mesh R3 1 (show 0 < c^2/100000000 by positivity)
  obtain ⟨nr,y,t⟩ := mesh R3 1 (by norm_num : (0:ℝ) < 1/100)
  obtain ⟨nv,z,j⟩ := mesh R3 1 (div_pos (P.atQ 0).pos (by norm_num : (0:ℝ) < 4))
  exact ⟨B,A,K,R,⟨⟨⟨⟨m,f,g,n,b,ns,s,nw,w,na,x,v⟩,⟨nr,y,t⟩,e⟩,r,nv,z,j⟩⟩⟩

end
end Voronoi.Chords
