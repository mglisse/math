import Voronoi.Breadth.Reserve
import Voronoi.Guard.Sites

/-!
# Contact data in a common band of radii
-/

namespace Voronoi.Breadth

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}

def bottom (S : Sample R3 χ) (i : Finset S.label) := (2:ℝ)^Guard.band S i

def datum (S : Sample R3 χ) (i : Finset S.label) (x : S.label) : R3 × R3 :=
  (S.Q i x,bottom S i • normal S i x)

theorem bottom_pos (S : Sample R3 χ) (i) : 0 < bottom S i := by
  unfold bottom
  positivity

theorem radius_ends (mi : i ∈ S.M) : bottom S i ≤ S.r i ∧ S.r i ≤ 2*bottom S i :=
  Dyadic.band (S.positive_r _ mi) (x:=S.r i) rfl

theorem datum_dist (e : Guard.band S i = Guard.band S j) (x y : S.label) :
    dist (datum S i x) (datum S j y) =
      max ‖S.Q i x-S.Q j y‖ (bottom S i*‖normal S i x-normal S j y‖) := by
  have t : bottom S j = bottom S i := congrArg (fun r : ℤ => (2:ℝ)^r) e.symm
  rw [Prod.dist_eq]
  simp only [datum,dist_eq_norm,t,← smul_sub,norm_smul,Real.norm_of_nonneg
    (bottom_pos S i).le]

theorem same_station (m : i ∈ S.M) (x y : S.label) :
    S.r i*‖normal S i x-normal S i y‖ = ‖S.Q i y-S.Q i x‖ := by
  rw [← Real.norm_of_nonneg (S.positive_r _ m).le,← norm_smul,smul_sub,
    residual m,residual m,sub_sub_sub_cancel_left]

theorem own_dist (m : i ∈ S.M) (x y : S.label) :
    dist (datum S i x) (datum S i y) = dist (S.Q i x) (S.Q i y) := by
  rw [datum_dist rfl,dist_eq_norm (S.Q i x)]
  apply max_eq_left
  rw [norm_sub_rev (S.Q i x),← same_station m]
  exact mul_le_mul_of_nonneg_right (radius_ends m).1 (norm_nonneg _)

def data (S : Sample R3 χ) (i : Finset S.label) := i.image (datum S i)

theorem data_size (m : i ∈ S.M) : Spatial.width (data S i) = S.d i := by
  apply le_antisymm
  · apply Spatial.width_le (S.positive_d _ m).le
    intro x hx y hy
    obtain ⟨a,p,rfl⟩ := mem_image.mp hx
    obtain ⟨b,t,rfl⟩ := mem_image.mp hy
    rw [own_dist m]
    exact (S.s.mark _ m).spread _ p _ t
  obtain ⟨a,p,b,t,e⟩ := (S.s.mark _ m).attained
  change dist (S.Q i a) (S.Q i b) = S.d i at e
  rw [← e,← own_dist m]
  exact Spatial.dist_le (mem_image_of_mem _ p) (mem_image_of_mem _ t)

abbrev Keys (S : Sample R3 χ) (n : ℕ) := Finset S.label → S.label → Fin n

structure Loan (S : Sample R3 χ) (η D : ℝ) (i j : Finset S.label) : Prop where
  mem : j ∈ S.M
  band : Guard.band S j = Guard.band S i
  size : S.d j = D
  large : S.d i ≤ D
  either : S.d i = D ∨ S.d i ≤ η*D
  close : ∀ x ∈ i, ∃ y ∈ j, ‖S.Q i x-S.Q j y‖ ≤ η*D ∧
    S.r i*‖normal S i x-normal S j y‖ ≤ η*D

structure Loans (S : Sample R3 χ) (η B : ℝ) (w : Finset S.label → ℝ)
    (tag : Keys S n) : Prop where
  cover : ∀ i ∈ S.M, ∃ j, Loan S η (w i) i j
  apart : ∀ i ∈ S.M, ∀ j ∈ S.M, Guard.band S i = Guard.band S j →
    16384*w i < η*w j → ∀ x ∈ i, ∀ y ∈ j, tag i x = tag j y →
      B*w i ≤ max ‖S.Q i x-S.Q j y‖ (S.r i*‖normal S i x-normal S j y‖)

end
end Voronoi.Breadth
