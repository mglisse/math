import Voronoi.Exponent.LowAngle
import Voronoi.Exponent.ShortArc

/-!
# Role estimates on a vertical segment

At the starting height, one observed foot for each label gives
reference vectors for the whole role. At the chosen edge the
horizontal residual has length at least c.
-/

namespace Voronoi.Exponent.Tall

open Height Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α : Type*} {A : α → Site E} {i : α}
variable {X M : E} {H K c ξ γ J μ : ℝ} {u : Units E}

structure Role (u : Units E) (X : E) (A : α → Site E) (i : α)
    (H K c ξ : ℝ) : Prop where
  data : ∀ k, Data u.s.N (A k) u.base H K
  ref_bound : ‖(A i).foot X‖ ≤ K
  ref_length : c ≤ ‖rad u.s.N X (A i)‖
  near : ∀ k, ‖axis u.s.N X (A k)-axis u.s.N X (A i)‖ ≤ 2*ξ

theorem Role.rad_size (r : Role u X A i H K c ξ) (l : Low u X H K ξ) :
    ‖rad u.s.N X (A i)‖ ≤ 2*K := by
  refine (norm_sub_le _ _).trans ?_
  unfold axis
  linarith only [l.hor,(h_bound u.s.unit _).trans r.ref_bound]

theorem Role.residual (r : Role u X A i H K c ξ) (l : Low u X H K ξ) (k : α) :
    ‖u.s.A (u.site (A k)) (u.query X)-rad u.s.N X (A i)‖ ≤ 3*ξ :=
  (l.at_base (r.data k) (r.near k)).2

theorem Role.base (r : Role u X A i H K c ξ) (l : Low u X H K ξ)
    (b : Bounds K γ J) (len : 1/J ≤ c) (sep : γ ≤ ‖M‖)
    (angle : ‖M‖^2/4 ≤ |inner ℝ M (rad u.s.N X (A i))|) (fine : 3*ξ ≤ μ)
    (skew : ∀ k t, k ≠ t → (A k).foot X ≠ (A t).foot X) :
    Base u.s (u.query X) (u.site ∘ A) (axis u.s.N X (A i))
      (rad u.s.N X (A i)) (Frame.direction M) J μ :=
  ⟨len.trans r.ref_length,b.angle_bound sep (r.rad_size l) angle,
    fun k => (l.vector (r.data k)).trans b.big,
    fun k => (l.at_base (r.data k) (r.near k)).1.trans fine,
    fun k => (r.residual l k).trans fine,fun k t e => shifted_skew u X (skew k t e)⟩

/-- All labels of the second role are aligned with the first
reference whenever the horizontal chord is short. -/
theorem Role.close (r : Role u X A i H K c ξ) (l : Low u X H K ξ) (k : α)
    (small : ‖axis u.s.N X (A i)-M‖ ≤ γ) :
    ‖u.s.A (u.site (A k)) (u.query X)-(h u.s.N X-M)‖ ≤ 3*ξ+γ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (rad u.s.N X (A i)) _).trans
    (add_le_add (r.residual l k) ?_)
  rw [rad,sub_sub_sub_cancel_left,norm_sub_rev]
  exact small

theorem frame (s : Scale E) (seed : Frame E) {R : E}
    (p : 0 < ‖R‖) (f : z s.N R = 0) :
    ∃ g : Frame E, g.N = Frame.direction R ∧ g.T = s.N ∧ ‖s.P g.e‖ = 1 := by
  have v : inner ℝ (Frame.direction R) s.N = 0 := by
    rw [Frame.direction,real_inner_smul_left,real_inner_comm s.N,← alt,f,mul_zero]
  obtain ⟨g,n,t,_⟩ := seed.with_axes (Frame.dir_unit p) s.unit v 0
  refine ⟨g,n,t,?_⟩
  have d : inner ℝ s.N g.e = 0 := t ▸ g.Te
  rw [Scale.P,Scale.axis_apply,d,mul_zero,zero_smul,add_zero,g.norme]

end Voronoi.Exponent.Tall
