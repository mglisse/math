import Voronoi.Aspect.Support

/-!
# A transverse displacement measured from any winning line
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

structure Beam (S : Sample R3 χ) (N : R3) (θ c : ℝ) : Prop where
  pt : 0 < θ
  size : 2*θ ≤ c
  unit : ‖N‖ = 1
  dir : ∀ i ∈ S.M, ∀ x ∈ i, ‖(S.L x).u-N‖ ≤ θ
  upper : ∀ i ∈ S.M, ∀ x ∈ i, ∀ y ∈ i,
    ‖(S.L x).residual (S.Q i y)‖ ≤ θ*S.d i
  across : ∀ i ∈ S.M, ∃ x ∈ i, ∃ y ∈ i,
    4000000*c*θ*S.d i ≤ ‖(S.L x).residual (S.Q i y)‖
  width : ∀ i ∈ S.M, ∀ x ∈ i, ∀ y ∈ i,
    dist (stretch N θ (S.Q i x)) (stretch N θ (S.Q i y)) ≤ S.d i

namespace Beam
variable (p : Beam S N θ c)
include p

theorem aligned : Aligned S c := by
  intro i m x h j l y v
  have t := norm_sub_le_norm_sub_add_norm_sub (S.L x).u N (S.L y).u
  rw [norm_sub_rev N] at t
  linarith only [t,p.dir _ m _ h,p.dir _ l _ v,p.size]

theorem gauge : Gauge S (stretch N θ) S.d :=
  ⟨S.positive_d,expanded p.pt,fun _ m _ _ x h _ =>
    station_step (S.L x) p.pt p.unit (p.dir _ m _ h) _ _,p.width⟩

end Beam

/-- Only the configuration supplying the obstacle needs to obey the
transverse width hypothesis. The other sphere can be of any shape. -/
structure AtMark (S : Sample R3 χ) (N : R3) (θ c : ℝ) (i : Finset S.label) : Prop where
  pt : 0 < θ
  size : 2*θ ≤ c
  unit : ‖N‖ = 1
  dir : ∀ x ∈ i, ‖(S.L x).u-N‖ ≤ θ
  upper : ∀ x ∈ i, ∀ y ∈ i, ‖(S.L x).residual (S.Q i y)‖ ≤ θ*S.d i
  across : ∃ x ∈ i, ∃ y ∈ i, 4000000*c*θ*S.d i ≤ ‖(S.L x).residual (S.Q i y)‖

theorem Beam.atMark (p : Beam S N θ c) (m : i ∈ S.M) : AtMark S N θ c i :=
  ⟨p.pt,p.size,p.unit,p.dir _ m,p.upper _ m,p.across _ m⟩

namespace AtMark
variable (p : AtMark S N θ c i)
include p

theorem aligned (h : x ∈ i) (l : y ∈ i) : ‖(S.L x).u-(S.L y).u‖ ≤ c := by
  have t := norm_sub_le_norm_sub_add_norm_sub (S.L x).u N (S.L y).u
  rw [norm_sub_rev N] at t
  linarith only [t,p.dir _ h,p.dir _ l,p.size]

theorem projected (h : x ∈ i) (l : y ∈ i) :
    ‖Height.h (S.L x).u (S.Q i y-S.Q i x)‖ ≤ θ*S.d i := by
  change ‖Height.h (S.L x).u (S.Q i y-(S.L x).foot (S.X i))‖ ≤ _
  rw [Bundle.residual]
  exact p.upper _ h _ l

/-- Among one distant contact and its projection onto the distant line,
one works even after an arbitrary common translation. -/
theorem extra (small : 1000*c ≤ 1) (h : x ∈ i) (W : R3) :
    ∃ y ∈ i, ∃ z ∈ i, 1000000*c*θ*S.d i ≤
      ‖Height.h (S.L x).u (W + ((S.L y).foot (S.Q i z)-S.Q i x))‖ := by
  obtain ⟨u,l,v,k,a⟩ := p.across
  have y := (S.L u).residual_orth (S.Q i v)
  let U := (S.L x).u
  let R := (S.L u).residual (S.Q i v)
  have lower : ‖R‖ ≤ 2*‖Height.h U R‖ := by
    have q := (abs_real_inner_le_norm (U-(S.L u).u) R).trans
      (mul_le_mul_of_nonneg_right (p.aligned h l) (norm_nonneg R))
    change inner ℝ (S.L u).u R = 0 at y
    rw [inner_sub_left,y,sub_zero] at q
    have t := norm_add_le (Height.h U R) (Height.z U R • U)
    rw [Height.split,norm_smul,show ‖U‖ = 1 from (S.L x).unit,mul_one,
      Real.norm_eq_abs,Height.alt] at t
    linarith only [t,q,mul_le_mul_of_nonneg_right small (norm_nonneg R),norm_nonneg R]
  let d := fun y => W + ((S.L y).foot (S.Q i v)-S.Q i x)
  have e : d v - d u = R := by
    unfold d
    rw [add_sub_add_left_eq_sub,sub_sub_sub_cancel_right]
    change (S.L v).atStation ((S.L v).station ((S.L v).atStation _)) - _ = _
    rw [Site.station_at]
    rfl
  have w := norm_sub_le (Height.h U (d v)) (Height.h U (d u))
  rw [← map_sub,e] at w
  change 4000000*c*θ*S.d i ≤ ‖R‖ at a
  rcases le_total ‖Height.h U (d u)‖ ‖Height.h U (d v)‖ with b|b
  · exact ⟨v,k,v,k,show _ ≤ ‖Height.h U (d v)‖ from by linarith only [a,w,b,lower]⟩
  exact ⟨u,l,v,k,show _ ≤ ‖Height.h U (d u)‖ from by linarith only [a,w,b,lower]⟩

end AtMark

end
end Voronoi.Aspect
