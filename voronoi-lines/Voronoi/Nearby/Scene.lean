import Voronoi.Nearby.Anchor
import Voronoi.Transverse.Scene

/-!
# From a common view to a vertical chart and back
-/

namespace Voronoi.Nearby

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {α β ι κ : Type} {n m k b q : ℕ}
variable {f g : ℕ → ℕ} {S : Sample R3 χ} {G : TestGraph S q} {N : R3}
variable {K H ξ C c η δ M R : ℝ} {D : ℕ}
variable {τ ε B D₀ : ℝ} {u v X Y U V : R3} {i j : Finset S.label} {x y : S.label}
variable {A J c₁ c₂ ρ ζ γ θ : ℝ} {a s l : Finset S.label}

open Height

def spanC (B : ℝ) := 2*(B+403)+403

theorem span_big (p : 0 ≤ B) : 201 ≤ spanC B := by
  unfold spanC
  linarith only [p]

theorem center_gap (a : Pose S i)
    (close : ‖view S i-N‖ ≤ B*aperture S i) :
    ‖S.X i-‖S.X i‖ • N‖ ≤ B*S.d i := by
  have t := mul_le_mul_of_nonneg_left close a.length.le
  rw [← Real.norm_of_nonneg a.length.le,← norm_smul,smul_sub,
    ← a.rep,Real.norm_of_nonneg a.length.le,mul_left_comm ‖S.X i‖,a.spread] at t
  exact t

theorem horiz (a : Pose S i) (unit : ‖N‖ = 1)
    (close : ‖view S i-N‖ ≤ B*aperture S i) :
    ‖S.W N i‖ ≤ B*S.d i :=
  (Grouping.offset_horizontal unit _ _).trans (center_gap a close)

theorem scene (w : Window A H S) (p : 0 ≤ B) (large : 2*spanC B ≤ H)
    (unit : ‖N‖ = 1) (close : ∀ i ∈ S.M, ‖view S i-N‖ ≤ B*aperture S i) :
    Axis S N (spanC B) := by
  refine ⟨unit,?_⟩
  intro i hi x hx
  have a := w.good _ hi
  refine Grouping.localized (M:=B+403) unit (S.positive_r _ hi)
    (a.size x hx) ?_ ?_ (by linarith only [p])
  · have u := norm_sub_le (S.X i-‖S.X i‖ • N) (S.Q i x)
    rw [sub_right_comm] at u
    have v := norm_sub_le (S.X i-S.Q i x-‖S.X i‖ • N) ((S.r i-‖S.X i‖) • N)
    rw [sub_smul,norm_sub_rev (S.r i • N) _,sub_sub_sub_cancel_right] at v
    rw [← sub_smul,norm_smul,Real.norm_eq_abs,unit,mul_one] at v
    change ‖S.X i-S.Q i x-S.r i • N‖ ≤ _
    linarith only [u,v,center_gap a (close i hi),a.size x hx,radius_gap a,a.pd,
      mul_nonneg p a.pd.le]
  · have r := mul_le_mul_of_nonneg_right large a.pd.le
    unfold spanC at r
    linarith only [r,(w.sm.2 i hi).le,a.pd]

theorem level_le (z : Axis S N C) (i : Finset S.label) :
    S.Z N i ≤ ‖S.X i‖ :=
  (le_abs_self _).trans (z_bound z.unit _)

theorem length_horizontal (z : Axis S N C) (hi : i ∈ S.M) :
    ‖S.X i‖ ≤ ‖S.W N i‖ + S.Z N i := by
  have t := norm_add_le (h N (S.X i)) (Height.z N (S.X i) • N)
  rw [Height.split,norm_smul,Real.norm_eq_abs,z.unit,mul_one,abs_of_pos (show 0 < Height.z N (S.X i) from z.alt hi)] at t
  exact t

theorem level_hi (w : Window A H S) (big : 201 ≤ C) (large : 4*C ≤ H)
    (z : Axis S N C) (hi : i ∈ S.M) : ‖S.X i‖ ≤ 2*S.Z N i := by
  have a := w.good _ hi
  obtain ⟨x,hx,_,_,_⟩ := (S.s.mark i hi).attained
  have u : ‖S.W N i‖ ≤ C*S.d i := (z.data _ hi _ hx).hor
  linarith only [length_horizontal z hi,u,(w.sm.2 _ hi).le,(abs_le.mp (radius_gap a)).1,
    mul_le_mul_of_nonneg_right big a.pd.le,mul_le_mul_of_nonneg_right large a.pd.le,a.pd]

theorem near_view (a : Pose S i) (z : Axis S N C)
    (small : ‖S.W N i‖ ≤ c*S.d i) :
    ‖view S i-N‖ ≤ 2*c*aperture S i := by
  apply le_of_mul_le_mul_left _ a.length
  rw [← Real.norm_of_nonneg a.length.le,← norm_smul,smul_sub,
    ← a.rep,Real.norm_of_nonneg a.length.le,mul_left_comm ‖S.X i‖,a.spread]
  have u := norm_sub_le (S.X i-S.Z N i • N) ((‖S.X i‖-S.Z N i) • N)
  rw [sub_smul,norm_sub_rev (‖S.X i‖ • N) _,sub_sub_sub_cancel_right] at u
  rw [← sub_smul,norm_smul,Real.norm_eq_abs,z.unit,mul_one,
    abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (level_le z i))] at u
  change ‖S.X i-‖S.X i‖ • N‖ ≤ ‖S.W N i‖ + _ at u
  linarith only [u,length_horizontal z a.mem,small]

/-- Minimize the aperture. This is the one common direction in (26). -/
theorem center (w : Window A H S) (p : 0 ≤ M) (ne : S.M.Nonempty)
    (close : ∀ i ∈ S.M, ∀ j ∈ S.M, ‖view S i-view S j‖ ≤ M*(aperture S i+aperture S j)) :
    ∃ N, ‖N‖ = 1 ∧ ∀ i ∈ S.M, ‖view S i-N‖ ≤ 2*M*aperture S i := by
  obtain ⟨j,hj,best⟩ := exists_min_image S.M (aperture S) ne
  exact ⟨view S j,(w.good _ hj).unit,fun i hi => by
    linarith only [close i hi j hj,mul_le_mul_of_nonneg_left (best i hi) p]⟩

end
end Voronoi.Nearby
