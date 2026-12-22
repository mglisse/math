import Voronoi.Precision.Square

/-!
# The aspect ratio is bounded by the direction of every pair
-/

namespace Voronoi.Precision

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {b : Frame R3} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}

/-- There is a largest transverse distance at every mark. -/
theorem widths (S : Sample R3 χ) :
    ∃ h : Finset S.label → ℝ, ∀ i ∈ S.M, Width S.L i (S.X i) (h i) := by
  have b (i) (mi : i ∈ S.M) : ∃ h, Width S.L i (S.X i) h := by
    obtain ⟨x,mx,_⟩ := (S.s.mark _ mi).attained
    letI : Nonempty ↥i := ⟨x,mx⟩
    let g (s : ↥i × ↥i) := ‖(S.L s.1).residual (S.Q i s.2)‖
    obtain ⟨⟨a,b⟩,v⟩ := Finite.exists_max g
    exact ⟨_,⟨a.val,a.property,b.val,b.property,le_rfl⟩,fun x m y n => v (⟨x,m⟩,⟨y,n⟩)⟩
  choose! h w using b
  exact ⟨h,w⟩

theorem diameter_le (p : Measurements S a t) (mi : i ∈ S.M) : S.d i ≤ t i := by
  obtain ⟨z,mz,w,mw,h⟩ := (p.band _ mi).1
  rw [one_mul] at h
  have d := Height.h_bound (S.L z).unit (S.Q i w-S.Q i z)
  rw [Stations.projected] at d
  have e := h.trans (d.trans (Aspect.span mi mz mw))
  apply le_of_mul_le_mul_left _ (p.pa _ mi)
  exact e.trans_eq ((p.size _ mi).trans (mul_comm ..))

theorem both (p : Measurements S a t) (mi : i ∈ S.M) (mx : x ∈ i) (my : y ∈ i) :
    Bundle.gap (S.L x).u (S.L y).u ≤ 6*a i := by
  obtain ⟨V,u,w⟩ := p.direction mi
  have e := (S.L x).face_same V
  have z := (S.L y).face_same V
  have eq := Bundle.gap_change ((S.L x).face V).unit ((S.L y).face V).unit
    (S.L x).unit (S.L y).unit (by rw [e.angle,real_inner_comm,z.angle,real_inner_comm])
  rw [← eq]
  apply Bundle.gap_le.trans
  have b := norm_sub_le_norm_sub_add_norm_sub ((S.L x).face V).u V ((S.L y).face V).u
  rw [norm_sub_rev V,Bundle.face_gap _ u,Bundle.face_gap _ u] at b
  linarith only [b,w _ mx,w _ my]

theorem aspect (p : Measurements S a t) (mi : i ∈ S.M) (mx : x ∈ i) (my : y ∈ i)
    (pa : 0 ≤ A) (sep : 6 ≤ A*Bundle.gap (S.L x).u (S.L y).u) :
    t i ≤ A*S.d i := by
  have v := sep.trans (mul_le_mul_of_nonneg_left (both p mi mx my) pa)
  rw [p.size _ mi]
  linarith only [mul_le_mul_of_nonneg_right v (p.pt _ mi).le]

end
end Voronoi.Precision
