import Voronoi.Exposure.Standard
import Voronoi.Width.Marks

/-!
# Localizing a viewing direction by a transverse pair
-/

namespace Voronoi.Transverse

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {α β γ ι κ : Type} {s t r d n m k b h q a L : ℕ}
variable {f g l : ℕ → ℕ} {S : Sample R3 χ} {G : TestGraph S q} {N : R3}
variable {K H p ξ C c η δ M R : ℝ} {D : ℕ}
variable {τ ε B D₀ : ℝ} {u v X Y U V : R3} {i j : Finset S.label} {x y : S.label}

/-- Two directions with a fixed positive angular gap can have only one
approximate common normal in a small cap. -/
def Across (K : ℝ) (u v : R3) :=
  ∀ U V : R3, ‖U‖ = 1 → ‖V‖ = 1 → ‖U-V‖ ≤ 1 →
    ‖U-V‖ ≤ K * (|inner ℝ u U| + |inner ℝ v U| + |inner ℝ u V| + |inner ℝ v V|)

theorem frame_gap (f : Frame R3) (a : ‖u‖ = 1) (b : ‖v‖ = 1) :
    1 ≤ |inner ℝ u v| + |inner ℝ u f.N| + |inner ℝ u f.T| +
        2*(|inner ℝ v f.N|+|inner ℝ v f.T|) := by
  have E := (Local.axis_bound f.norme u).trans_eq a
  have s := f.norm_bound u
  have t := f.norm_bound v
  rw [a] at s
  rw [b] at t
  have z := Local.third_component f (X:=v) a.le
  have k := abs_sub (inner ℝ u v) (inner ℝ u v - inner ℝ v f.e * inner ℝ u f.e)
  rw [sub_sub_cancel,abs_mul] at k
  linarith only [s,k,z,mul_le_mul_of_nonneg_right t (abs_nonneg (inner ℝ u f.e)),
    mul_le_mul_of_nonneg_left E
      (add_nonneg (abs_nonneg (inner ℝ v f.N)) (abs_nonneg (inner ℝ v f.T)))]

theorem two_axes (u : R3) (p : 0 < ‖U-V‖) (h : ‖U-V‖ ≤ ‖U+V‖) :
    (|inner ℝ u (Frame.direction (U+V))|+|inner ℝ u (Frame.direction (U-V))|)*‖U-V‖ ≤
      2*(|inner ℝ u U|+|inner ℝ u V|) := by
  have x : ‖U+V‖ * inner ℝ u (Frame.direction (U+V)) = inner ℝ u U + inner ℝ u V := by
    rw [← real_inner_smul_right,← Frame.dir_eq (p.trans_le h),inner_add_right]
  have y : ‖U-V‖ * inner ℝ u (Frame.direction (U-V)) = inner ℝ u U - inner ℝ u V := by
    rw [← real_inner_smul_right,← Frame.dir_eq p,inner_sub_right]
  have ex := congrArg (abs : ℝ → ℝ) x
  have ey := congrArg (abs : ℝ → ℝ) y
  rw [abs_mul,abs_of_pos (p.trans_le h)] at ex
  rw [abs_mul,abs_of_pos p] at ey
  linarith only [ex,ey,abs_add_le (inner ℝ u U) (inner ℝ u V),
    abs_sub (inner ℝ u U) (inner ℝ u V),
    mul_le_mul_of_nonneg_right h (abs_nonneg (inner ℝ u (Frame.direction (U+V))))]

theorem across (p : 0 < τ) (a : ‖u‖ = 1) (b : ‖v‖ = 1)
    (sep : |inner ℝ u v| ≤ 1-τ) : Across (4/τ) u v := by
  intro U V c d l
  rcases (norm_nonneg (U-V)).eq_or_lt with z|z
  · rw [← z]
    positivity
  have orth : inner ℝ (U+V) (U-V) = 0 := by
    rw [inner_add_left,inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq,c,d,real_inner_comm V U]
    ring
  have large : ‖U-V‖ ≤ ‖U+V‖ := by
    have e := norm_add_le (U+V) (U-V)
    rw [show U+V+(U-V) = (2:ℝ) • U by module,norm_smul,c,Real.norm_eq_abs] at e
    norm_num at e
    linarith only [l,e]
  have h : inner ℝ (Frame.direction (U+V)) (Frame.direction (U-V)) = 0 := by
    rw [Frame.direction,Frame.direction,real_inner_smul_left,real_inner_smul_right,orth,mul_zero,
      mul_zero]
  obtain ⟨f,n,t,_⟩ := Frame.euclidean.with_axes (Frame.dir_unit (z.trans_le large))
    (Frame.dir_unit z) h 0
  have r := frame_gap f a b
  rw [n,t] at r
  rw [div_mul_eq_mul_div,le_div_iff₀ p]
  linarith only [mul_le_mul_of_nonneg_right r z.le,
    mul_le_mul_of_nonneg_right sep z.le,two_axes u z large,two_axes v z large,
    mul_nonneg (add_nonneg (abs_nonneg (inner ℝ u (Frame.direction (U+V))))
      (abs_nonneg (inner ℝ u (Frame.direction (U-V))))) z.le]

end
end Voronoi.Transverse
