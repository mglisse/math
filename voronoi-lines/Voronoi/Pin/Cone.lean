import Voronoi.Bundle.Cone

/-!
# Measuring a cone of directions without a lower bound on contact distances
-/

namespace Voronoi.Pin

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O T X Y U V : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R ρ κ : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {f : ℕ → ℕ} {w : Finset S.label → ℝ}

/-- The measuring map expands the two transverse coordinates by 1/θ.
It preserves each individual station displacement and each diameter. -/
structure Cone (τ θ : ℝ) (N : R3) (S : Sample R3 χ) : Prop where
  pt : 0 < θ
  unit : ‖N‖ = 1
  cap : θ ≤ 1
  facing : ∀ i ∈ S.M, ∀ x ∈ i, ‖(S.L x).u-N‖ ≤ θ/2
  angle : ∀ ⦃i x y⦄, S.Hit i x y → τ*θ ≤ ‖(S.L x).u-(S.L y).u‖
  length : ∀ i ∈ S.M, 201*S.d i < S.r i
  upper : ∀ i ∈ S.M, ∀ x ∈ i, ∀ y ∈ i,
    dist (stretch N θ (S.Q i x)) (stretch N θ (S.Q i y)) ≤ S.d i

namespace Cone
variable (p : Cone τ θ N S)
include p

theorem sub {F} (m : F ⊆ S.M) : Cone τ θ N (S.within F m) :=
  ⟨p.pt,p.unit,p.cap,fun _ e => p.facing _ (m e),
    fun _ _ _ a => p.angle ⟨m a.mem,a.left,a.right,a.ne⟩,
    fun _ e => p.length _ (m e),fun _ e => p.upper _ (m e)⟩

theorem shift (O : R3) : Cone τ θ N (S.inUnits O one_pos) := by
  refine ⟨p.pt,p.unit,p.cap,p.facing,
    fun _ _ _ a => p.angle ⟨a.mem,a.left,a.right,a.ne⟩,?_,?_⟩
  · intro j hj
    change 201*(S.d j/1) < S.r j/1
    rw [div_one,div_one]
    exact p.length _ hj
  intro j hj x hx y hy
  rw [measure_shift p.pt]
  exact (p.upper _ hj _ hx _ hy).trans_eq (div_one (S.d j)).symm

theorem close (hi : i ∈ S.M) (hx : x ∈ i) : ‖(S.L x).u-N‖ ≤ θ := by
  linarith only [p.facing _ hi _ hx,p.pt]

theorem turn (a : S.Hit i x y) : ‖(S.L x).u-(S.L y).u‖ ≤ θ := by
  linarith only [p.facing _ a.mem _ a.left,p.facing _ a.mem _ a.right,
    norm_sub_le_norm_sub_add_norm_sub (S.L x).u N (S.L y).u,norm_sub_rev (S.L y).u N]

theorem gauge : Gauge S (stretch N θ) S.d :=
  ⟨S.positive_d,expanded p.pt,
    fun _ hi _ _ x hx _ => station_step (S.L x) p.pt p.unit (p.close hi hx) _ _,p.upper⟩

theorem ordinary {Q Z : R3} (h : dist (stretch N θ Q) (stretch N θ Z) ≤ d) :
    dist Q Z ≤ d := (expanded p.pt _ _).trans h

theorem radius (m : i ∈ S.M) (h : x ∈ i)
    (tiny : dist (stretch N θ (S.Q i x)) (stretch N θ 0) ≤ d) :
    ‖S.Q i x‖ ≤ d ∧ ‖(S.L x).p‖ ≤ 2*θ*d :=
  ⟨by simpa only [dist_zero_right] using p.ordinary tiny,
    near_offset p.pt p.unit _ (p.close m h) _ tiny⟩

end Cone

end
end Voronoi.Pin
