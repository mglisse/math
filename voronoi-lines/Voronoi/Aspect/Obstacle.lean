import Voronoi.Aspect.Beam

/-!
# A weighted pair of points with a transverse component and positive pressure
-/

namespace Voronoi.Aspect

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {z z' : S.label}
open Breadth
open Bundle (stretch expanded projection station_step measured translate perpendicular)
variable {m l₀' : ℕ}

structure Obstacle (S : Sample R3 χ) (θ c : ℝ) (i : Finset S.label) (x : S.label) (W : R3) :
    Prop where
  length : ‖W‖ ≤ 34*S.d i
  size : ‖Height.h (S.L x).u W‖ ∈ Set.Icc (1000000*c*θ*S.d i) (100*θ*S.d i)
  power : S.r i*inner ℝ (normal S i x) W ∈ Set.Icc (3*(S.d i)^2) (20*(S.d i)^2)
  outside : ∀ j ∈ S.M, ∀ y ∈ j, ‖S.Q j y-S.Q i x‖ ≤ S.d i →
    S.r j*inner ℝ (normal S j y) (W-(33:ℝ) • (S.Q j y-S.Q i x)) ≤ 100*(S.d i)^2

private theorem outer (mi : i ∈ S.M) (mx : x ∈ i) (l : u ∈ i)
    (T : R3)
    (size : ‖(S.L y).foot T-S.Q i x‖ ≤ 2*S.d i)
    (mj : j ∈ S.M) (a : z ∈ j) (d : ‖S.Q j z-S.Q i x‖ ≤ S.d i) :
    S.r j*inner ℝ (normal S j z)
      ((32:ℝ) • (S.Q i u-S.Q i x) + ((S.L y).foot T-S.Q i x)-(33:ℝ) • (S.Q j z-S.Q i x))
      ≤ 100*(S.d i)^2 := by
  have t := support mj a i u
  have s := test mj a y ((S.L y).station T)
  change 2*S.r j*inner ℝ (normal S j z) ((S.L y).foot T-S.Q j z) ≤
    ‖(S.L y).foot T-S.Q j z‖^2 at s
  have l₀ : ‖S.Q i u-S.Q j z‖ ≤ 2*S.d i := by
    linarith only [norm_sub_le_norm_sub_add_norm_sub (S.Q i u) (S.Q i x) (S.Q j z),
      span mi mx l,show ‖S.Q i x-S.Q j z‖ ≤ S.d i by rwa [norm_sub_rev]]
  have l₁ : ‖(S.L y).foot T-S.Q j z‖ ≤ 3*S.d i := by
    linarith only [norm_sub_le_norm_sub_add_norm_sub ((S.L y).foot T) (S.Q i x) (S.Q j z),
      size,show ‖S.Q i x-S.Q j z‖ ≤ S.d i by rwa [norm_sub_rev]]
  rw [show (32:ℝ) • (S.Q i u-S.Q i x) + ((S.L y).foot T-S.Q i x)-(33:ℝ) • (S.Q j z-S.Q i x) =
    (32:ℝ) • (S.Q i u-S.Q j z) + ((S.L y).foot T-S.Q j z) by module,
    inner_add_right,real_inner_smul_right]
  linarith only [s,t,pow_le_pow_left₀ (norm_nonneg _) l₀ 2,pow_le_pow_left₀ (norm_nonneg _) l₁ 2,
    sq_nonneg (S.d i)]

private theorem distant (m : i ∈ S.M) (x : S.label) :
    ∃ y ∈ i, S.d i ≤ 2*‖S.Q i y-S.Q i x‖ := by
  obtain ⟨y,h,z,l,a⟩ := (S.s.mark _ m).attained
  change dist (S.Q i y) (S.Q i z) = S.d i at a
  rw [dist_eq_norm] at a
  have t := norm_sub_le (S.Q i y-S.Q i x) (S.Q i z-S.Q i x)
  rw [sub_sub_sub_cancel_right,a] at t
  rcases le_total ‖S.Q i z-S.Q i x‖ ‖S.Q i y-S.Q i x‖ with v|v
  · exact ⟨y,h,by linarith only [t,v]⟩
  exact ⟨z,l,by linarith only [t,v]⟩

theorem obstacle (p : AtMark S N θ c i) (small : 1000*c ≤ 1) (m : i ∈ S.M) (h : x ∈ i) :
    ∃ W, Obstacle S θ c i x W := by
  obtain ⟨u,l,d⟩ := distant m x
  let F := S.Q i u-S.Q i x
  obtain ⟨y,b,z,k,g⟩ := p.extra small h ((32:ℝ) • F)
  let A := (S.L y).foot (S.Q i z)
  have f : ‖F‖ ≤ S.d i := span m h l
  have dist : ‖A-S.Q i y‖ ≤ S.d i := by
    have e : A-S.Q i y = Height.z (S.L y).u (S.Q i z-S.Q i y) • (S.L y).u := by
      have r : Height.h (S.L y).u (S.Q i z-S.Q i y) = S.Q i z-A :=
        Bundle.residual (S.L y) _ _
      rw [Height.horizontal] at r
      calc
        _ = S.Q i z-S.Q i y-(S.Q i z-A) := by abel
        _ = _ := by rw [← r]; abel
    rw [e,norm_smul,(S.L y).unit,mul_one,Real.norm_eq_abs]
    exact (Height.z_bound (S.L y).unit _).trans (span m b k)
  have s : ‖A-S.Q i x‖ ≤ 2*S.d i := by
    linarith only [norm_sub_le_norm_sub_add_norm_sub A (S.Q i y) (S.Q i x),dist,span m h b]
  refine ⟨(32:ℝ) • F + (A-S.Q i x),?_,⟨g,?_⟩,?_,?_⟩
  · apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 32)]
    linarith only [s,f]
  · have e : A-S.Q i x = (S.Q i z-S.Q i x)-(S.L y).residual (S.Q i z) := by
      unfold A Site.residual; abel
    rw [e,map_add,map_smul,map_sub _ (S.Q i z-S.Q i x)]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 32)]
    have a : ‖Height.h (S.L x).u F‖ ≤ θ*S.d i := p.projected h l
    linarith only [a,p.projected h k,
      norm_sub_le (Height.h (S.L x).u (S.Q i z-S.Q i x))
        (Height.h (S.L x).u ((S.L y).residual (S.Q i z))),
      (Height.h_bound (S.L x).unit _).trans (p.upper _ b _ k),mul_pos p.pt (S.positive_d _ m)]
  · rw [inner_add_right,real_inner_smul_right]
    have w : 2*S.r i*inner ℝ (normal S i x) F = ‖F‖^2 := chord m h l
    have v := loss m h b (S.Q i z)
    change 2*S.r i*inner ℝ (normal S i x) (A-S.Q i x) = ‖A-S.Q i x‖^2-‖A-S.Q i y‖^2 at v
    constructor <;> linarith only [w,v,pow_le_pow_left₀ (S.positive_d _ m).le d 2,
      pow_le_pow_left₀ (norm_nonneg _) f 2,pow_le_pow_left₀ (norm_nonneg _) s 2,
      pow_le_pow_left₀ (norm_nonneg _) dist 2,sq_nonneg ‖A-S.Q i x‖,sq_nonneg ‖A-S.Q i y‖,
      sq_nonneg (S.d i)]
  exact fun _ a _ e => outer (y:=y) m h l _ s a e

end
end Voronoi.Aspect
