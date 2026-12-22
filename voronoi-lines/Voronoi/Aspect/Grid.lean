import Voronoi.Aspect.Beam

/-!
# Contact position and normal in reciprocal units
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

def datum (S : Sample R3 χ) (N : R3) (θ : ℝ) (i : Finset S.label) (x : S.label) :=
  (stretch N θ (S.Q i x),(θ*bottom S i) • normal S i x)

theorem datum_dist (pt : 0 < θ) (e : Guard.band S i = Guard.band S j) (x y : S.label) :
    dist (datum S N θ i x) (datum S N θ j y) =
      max (dist (stretch N θ (S.Q i x)) (stretch N θ (S.Q j y)))
        (θ*bottom S i*‖normal S i x-normal S j y‖) := by
  have t : bottom S j = bottom S i := congrArg (fun r : ℤ => (2:ℝ)^r) e.symm
  rw [Prod.dist_eq]
  simp only [datum,t,dist_eq_norm ((θ*bottom S i) • normal S i x),← smul_sub,norm_smul,
    Real.norm_of_nonneg (mul_pos pt (bottom_pos S i)).le]

def cloud (S : Sample R3 χ) (N : R3) (θ : ℝ) (i : Finset S.label) := i.image (datum S N θ i)

theorem cloud_size (p : Beam S N θ c) (t : θ ≤ 1) (m : i ∈ S.M) :
    Spatial.width (cloud S N θ i) = S.d i := by
  apply le_antisymm
  · apply Spatial.width_le (S.positive_d _ m).le
    intro x hx y hy
    obtain ⟨a,u,rfl⟩ := mem_image.mp hx
    obtain ⟨b,v,rfl⟩ := mem_image.mp hy
    rw [datum_dist p.pt rfl]
    refine max_le (p.width _ m _ u _ v) ?_
    have l := mul_le_of_le_one_left (bottom_pos S i).le t
    exact (mul_le_mul_of_nonneg_right (l.trans (radius_ends m).1) (norm_nonneg _)).trans
      ((same_station m _ _).le.trans (span m u v))
  obtain ⟨a,u,b,v,e⟩ := (S.s.mark _ m).attained
  change dist (S.Q i a) (S.Q i b) = S.d i at e
  have h := Spatial.dist_le (mem_image_of_mem (datum S N θ i) u)
    (mem_image_of_mem (datum S N θ i) v)
  rw [datum_dist p.pt rfl] at h
  exact e.ge.trans ((expanded p.pt _ _).trans ((le_max_left _ _).trans h))

structure Loan (S : Sample R3 χ) (N : R3) (θ η D : ℝ) (i j : Finset S.label) : Prop where
  mem : j ∈ S.M
  band : Guard.band S j = Guard.band S i
  size : S.d j = D
  large : S.d i ≤ D
  either : S.d i = D ∨ S.d i ≤ η*D
  close : ∀ x ∈ i, ∃ y ∈ j, dist (stretch N θ (S.Q i x)) (stretch N θ (S.Q j y)) ≤ η*D ∧
    θ*S.r i*‖normal S i x-normal S j y‖ ≤ η*D

structure Loans (S : Sample R3 χ) (N : R3) (θ η B : ℝ) (w : Finset S.label → ℝ)
    (tag : Keys S n) : Prop where
  cover : ∀ i ∈ S.M, ∃ j, Loan S N θ η (w i) i j
  apart : ∀ i ∈ S.M, ∀ j ∈ S.M, Guard.band S i = Guard.band S j →
    16384*w i < η*w j → ∀ x ∈ i, ∀ y ∈ j, tag i x = tag j y →
      B*w i ≤ max (dist (stretch N θ (S.Q i x)) (stretch N θ (S.Q j y)))
        (θ*S.r i*‖normal S i x-normal S j y‖)

end
end Voronoi.Aspect
