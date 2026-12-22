import Voronoi.Aspect.Begin
import Voronoi.Breadth.Count
import Voronoi.Bundle.Caps

/-!
# The diameter chord controls directions and radius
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

open Bundle (gap)

def BandAt {α : Type} (L : α → Site R3) (τ a : ℝ) (i : Finset α) (X : R3) (d : ℝ) :=
  BroadAt L (τ*a) i X d ∧
  ∀ x ∈ i, ∀ y ∈ i, ‖(L x).residual ((L y).foot X)‖ ≤ a*d

def Band (S : Sample R3 χ) (τ a : ℝ) :=
  ∀ i ∈ S.M, BandAt S.L τ a i (S.X i) (S.d i)

namespace Band
variable (p : Band S τ a)
include p

theorem sub (b : I ⊆ S.M) : Band (S.within I b) τ a := fun _ m => p _ (b m)

theorem face (N : R3) : Band (Bundle.orient S N) τ a := by
  refine fun i m => ⟨spread_orient (fun _ h => (p _ h).1) N i m,?_⟩
  intro x h y k
  change ‖((S.L x).face N).residual (((S.L y).face N).foot (S.X i))‖ ≤ a*S.d i
  rw [((S.L y).face_same N).foot,Site.residual,((S.L x).face_same N).foot]
  exact (p _ m).2 _ h _ k

theorem short (m : i ∈ S.M) : S.d i ≤ 2*a*S.r i := by
  obtain ⟨x,y,h,t⟩ := Bundle.achieved m
  rw [dist_eq_norm] at t
  have v := Breadth.chord m h.right h.left
  rw [t] at v
  have g : ‖Height.h (S.L y).u (S.Q i x-S.Q i y)‖ ≤ a*S.d i := by
    change ‖Height.h (S.L y).u (S.Q i x-(S.L y).foot (S.X i))‖ ≤ _
    rw [Bundle.residual]
    exact (p _ m).2 _ h.right _ h.left
  have b := (real_inner_le_norm (normal S i y) _).trans
    (mul_le_mul_of_nonneg_left g (norm_nonneg _))
  rw [norm_normal m h.right,one_mul,Height.horizontal,inner_sub_right,
    real_inner_smul_right,real_inner_comm (S.L y).u,normal_orth,mul_zero,sub_zero] at b
  apply le_of_mul_le_mul_right _ (S.positive_d _ m)
  linarith only [v,mul_le_mul_of_nonneg_left b (S.positive_r _ m).le]

theorem direction (pa : 0 < a) (m : i ∈ S.M) :
    ∃ V, ‖V‖ = 1 ∧ ∀ x ∈ i, gap (S.L x).u V ≤ 3*a := by
  obtain ⟨y,z,h,t⟩ := Bundle.achieved m
  rw [dist_eq_norm] at t
  have d := S.positive_d _ m
  have e := d.trans_eq t.symm
  let V := Frame.direction (S.Q i y-S.Q i z)
  have f : S.Q i y-S.Q i z = S.d i • V := (Frame.dir_eq e).trans (by rw [t])
  refine ⟨V,Frame.dir_unit e,?_⟩
  intro x l
  let U := (S.L x).u
  have g : ‖Height.h U V‖ ≤ 2*a := by
    apply le_of_mul_le_mul_left _ d
    rw [← Real.norm_of_nonneg d.le,← norm_smul,← map_smul,← f]
    have b : Height.h U (S.Q i y-S.Q i z) =
        (S.L x).residual (S.Q i y)-(S.L x).residual (S.Q i z) := by
      rw [← Bundle.residual (S.L x) (S.X i) (S.Q i y),
        ← Bundle.residual (S.L x) (S.X i) (S.Q i z),← map_sub,sub_sub_sub_cancel_right]
    rw [b,Real.norm_of_nonneg d.le]
    refine (norm_sub_le _ _).trans ?_
    have b₁ : ‖(S.L x).residual (S.Q i y)‖ ≤ a*S.d i := (p _ m).2 _ l _ h.left
    have b₂ : ‖(S.L x).residual (S.Q i z)‖ ≤ a*S.d i := (p _ m).2 _ l _ h.right
    linarith only [b₁,b₂]
  apply le_of_sq_le_sq _ (by positivity)
  have u : ‖U‖ = 1 := (S.L x).unit
  have v : ‖V‖ = 1 := Frame.dir_unit e
  rw [Bundle.gap_sq u v]
  have z := Height.normSq u V
  rw [v,Height.alt,← sq_abs (inner ℝ U V)] at z
  have small : |inner ℝ U V| ≤ 1 := by
    simpa only [u,v,one_mul] using abs_real_inner_le_norm U V
  have b : |inner ℝ U V| * |inner ℝ U V| ≤ |inner ℝ U V| :=
    mul_le_of_le_one_left (abs_nonneg _) small
  linarith only [z,b,
    pow_le_pow_left₀ (norm_nonneg _) g 2,sq_nonneg a]

end Band

end
end Voronoi.Aspect
