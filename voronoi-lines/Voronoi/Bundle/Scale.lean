import Voronoi.Bundle.Stretch
import Voronoi.Transverse.Plan

/-!
# A sample of marks measured on two scales
-/

namespace Voronoi.Bundle

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N T X Y U V : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {f : ℕ → ℕ} {w : Finset S.label → ℝ}

theorem contract (p : 0 < θ) (a : θ ≤ 1) (u₀ : ‖N‖ = 1) (X Y : R3) :
    θ*dist (stretch N θ X) (stretch N θ Y) ≤ dist X Y := by
  rw [measured p,mul_max_of_nonneg _ _ p.le,mul_inv_cancel_left₀ p.ne',max_le_iff,dist_eq_norm]
  exact ⟨mul_le_of_le_one_left (norm_nonneg _) a,Height.h_bound u₀ _⟩

/-- All directions are in a cone. The constants controlling the
chords and directions are relative to the scales within this cone. -/
structure Scale (c δ θ : ℝ) (N : R3) (S : Sample R3 χ) (w : Finset S.label → ℝ) : Prop where
  pt : 0 < θ
  unit : ‖N‖ = 1
  cap : θ ≤ 1
  step : 2*θ ≤ c
  small : 402*θ ≤ δ*c
  facing : ∀ i ∈ S.M, ∀ x ∈ i, ‖(S.L x).u-N‖ ≤ θ/2
  angle : ∀ ⦃i x y⦄, S.Hit i x y → c*θ ≤ ‖(S.L x).u-(S.L y).u‖
  length : ∀ i ∈ S.M, 201*S.d i < S.r i
  width : ∀ i ∈ S.M, S.d i ≤ w i
  along : ∀ ⦃i x y⦄, S.Hit i x y → 6*c*S.d i ≤ dist (S.Q i x) (S.Q i y)
  lower : ∀ ⦃i x y⦄, S.Hit i x y →
    100*c*w i ≤ dist (stretch N θ (S.Q i x)) (stretch N θ (S.Q i y))
  upper : ∀ i ∈ S.M, ∀ x ∈ i, ∀ y ∈ i,
    dist (stretch N θ (S.Q i x)) (stretch N θ (S.Q i y)) ≤ w i

namespace Scale
variable (p : Scale c δ θ N S w)
include p

theorem sub {F} (m : F ⊆ S.M) : Scale c δ θ N (S.within F m) w :=
  ⟨p.pt,p.unit,p.cap,p.step,p.small,fun _ e => p.facing _ (m e),
    fun _ _ _ a => p.angle ⟨m a.mem,a.left,a.right,a.ne⟩,fun _ e => p.length _ (m e),
    fun _ e => p.width _ (m e),fun _ _ _ a => p.along ⟨m a.mem,a.left,a.right,a.ne⟩,
    fun _ _ _ a => p.lower ⟨m a.mem,a.left,a.right,a.ne⟩,fun _ e => p.upper _ (m e)⟩

theorem shift (O : R3) : Scale c δ θ N (S.inUnits O one_pos) w := by
  refine ⟨p.pt,p.unit,p.cap,p.step,p.small,p.facing,
    fun _ _ _ a => p.angle ⟨a.mem,a.left,a.right,a.ne⟩,?_,?_,?_,?_,?_⟩
  · intro j hj
    change 201*(S.d j/1) < S.r j/1
    rw [div_one,div_one]
    exact p.length _ hj
  · intro j hj
    exact (div_one (S.d j)).le.trans (p.width _ hj)
  · intro j x y s
    rw [translated_foot,translated_foot,dist_sub_right]
    change 6*c*(S.d j/1) ≤ _
    rw [div_one]
    exact p.along ⟨s.mem,s.left,s.right,s.ne⟩
  · intro j x y s
    rw [measure_shift p.pt]
    exact p.lower ⟨s.mem,s.left,s.right,s.ne⟩
  intro j hj x hx y hy
  rw [measure_shift p.pt]
  exact p.upper _ hj _ hx _ hy

theorem close (hi : i ∈ S.M) (hx : x ∈ i) : ‖(S.L x).u-N‖ ≤ θ := by
  linarith only [p.facing _ hi _ hx,p.pt]

theorem turn (a : S.Hit i x y) : ‖(S.L x).u-(S.L y).u‖ ≤ θ := by
  linarith only [p.facing _ a.mem _ a.left,p.facing _ a.mem _ a.right,
    norm_sub_le_norm_sub_add_norm_sub (S.L x).u N (S.L y).u,norm_sub_rev (S.L y).u N]

theorem gauge : Gauge S (stretch N θ) w :=
  ⟨fun _ h => (S.positive_d _ h).trans_le (p.width _ h),expanded p.pt,
    fun _ hi _ _ x hx _ => station_step (S.L x) p.pt p.unit (p.close hi hx) _ _,p.upper⟩

theorem chord (a : S.Hit i x y) :
    100*c*θ*w i ≤ ‖(S.L x).p-(S.L y).p‖+θ*(‖S.Q i x‖+‖S.Q i y‖) := by
  have g : θ*dist (stretch N θ (S.Q i x)) (stretch N θ (S.Q i y)) ≤
      ‖(S.L x).p-(S.L y).p‖+θ*(‖S.Q i x‖+‖S.Q i y‖) :=
    stretched_chord _ _ p.pt p.unit _ (p.close a.mem a.left) (p.close a.mem a.right)
  linarith only [g,mul_le_mul_of_nonneg_left (p.lower a) p.pt.le]

end Scale

end
end Voronoi.Bundle
