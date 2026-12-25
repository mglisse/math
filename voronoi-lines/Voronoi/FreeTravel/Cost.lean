import Voronoi.FreeTravel.Directions

/-!
# A uniform bound when one scale separates diameter and pressure
-/

namespace Voronoi.FreeTravel

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Tier
open scoped Classical
noncomputable section

variable {d n m b h : ℕ} {S : Sample R3 (some d)}
variable {i j : Finset S.label} {I : Finset (Finset S.label)}
variable {a t : Finset S.label → ℝ} {x y : S.label}
variable {U N : R3} {c ε η J H D K R M θ : ℝ} {f g : ℕ → ℕ}

def Between (K : ℝ) (S : Sample R3 (some d)) :=
  ∃ a t H, Paths.Measurements S a t ∧ 0 < H ∧ ∀ i ∈ S.M, K*S.d i ≤ H ∧ H ≤ t i

theorem cost (d : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ Guard.Bound (χ:=some d) (Between K) (Rate .height 1) := by
  obtain ⟨M,θ,_,v,pt,p⟩ := TravelBoxes.bound d 1
  let c := min θ (1/1000)
  have pc : 0 < c := lt_min pt (by norm_num)
  have tiny : 1000*c ≤ 1 := by linarith only [show c ≤ 1/1000 from min_le_right _ _]
  obtain ⟨ε,η,J,g⟩ := Setup.make pc tiny
  have cap : c ≤ min θ (1/8) := min_le_min le_rfl (by norm_num)
  obtain ⟨f,s,y⟩ := direction g (directed g v cap p)
  let K := max (1000000*M) (64/c)
  have cut : 1000000*M ≤ K := le_max_left _ _
  have fee : 64 ≤ K*c := (div_le_iff₀ pc).mp (le_max_right _ _)
  have one : 1 ≤ K := by linarith only [cut,v]
  have pk := zero_lt_one.trans_le one
  refine ⟨K,one,f,s,?_⟩
  rintro S ⟨a,t,H,w,b,u⟩
  let D := H/K
  have pd : 0 < D := div_pos b pk
  have eq : K*D = H := mul_div_cancel₀ _ pk.ne'
  have short (i) (m : i ∈ S.M) : S.d i ≤ D := (le_div_iff₀' pk).mpr (u _ m).1
  apply y S
  refine ⟨H,D,a,t,w,pd,(mul_le_mul_of_nonneg_right cut pd.le).trans_eq eq,
    short,?_,fun _ m => (u _ m).2⟩
  intro i m
  have r := (mul_le_mul_of_nonneg_right (u _ m).2 (w.pa _ m).le).trans_eq (w.size _ m).symm
  apply le_of_mul_le_mul_left _ b
  linarith only [r,short _ m,mul_le_mul_of_nonneg_right fee pd.le,congrArg (·*c) eq]

end
end Voronoi.FreeTravel
