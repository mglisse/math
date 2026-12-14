import Voronoi.Arbitrary.Unrestricted

/-!
# Shared feet, distinct lines and their common normal
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}

/-- No coincident lines. Parallel lines with different positions are allowed. -/
def Distinct (L : α → Site R3) :=
  ∀ i j, i ≠ j → ∀ x, (L i).foot x = (L j).foot x → |inner ℝ (L i).u (L j).u| < 1

variable {a₁ a₂ : Site R3}

theorem expand_score (a : Site R3) (x v : R3) (t : ℝ) :
    a.score (x + t • v) = a.score x + t * inner ℝ (a.foot x) v +
      (t * inner ℝ a.u v)^2 / 2 := by
  simp only [Site.score,Site.station,Site.foot,Site.atStation,inner_add_right,
    real_inner_smul_right,inner_add_left,real_inner_smul_left]
  ring

@[simp] theorem foot_at (a : Site R3) (t : ℝ) : a.foot (a.atStation t) = a.atStation t := by
  simp [Site.foot]

@[simp] theorem foot_self (a : Site R3) (x : R3) : a.foot (a.foot x) = a.foot x :=
  foot_at a _

theorem on_line (a : Site R3) (h : a.foot p = p) :
    a.score p = ‖p‖^2 / 2 := by
  have g := a.power p
  rw [h,real_inner_self_eq_norm_sq] at g
  linarith only [g]

theorem on_wins (h : a₁.foot p = p) (a₂ : Site R3) : a₂.score p ≤ a₁.score p := by
  rw [on_line _ h]
  linarith only [a₂.distance p,sq_nonneg ‖a₂.residual p‖]

theorem on_of_tie (h : a₁.foot p = p) (e : a₁.score p = a₂.score p) : a₂.foot p = p := by
  have g := a₂.distance p
  rw [← e,on_line _ h] at g
  have f : a₂.residual p = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    (by linarith only [g] : ‖a₂.residual p‖^2 = 0))
  exact (sub_eq_zero.mp f).symm

theorem angle_gap (h : |inner ℝ a₁.u a₂.u| < 1) : 0 < 1-(inner ℝ a₁.u a₂.u)^2 := by
  obtain ⟨l,r⟩ := abs_lt.mp h
  nlinarith only [mul_pos (sub_pos.mpr r) (sub_pos.mpr l)]

theorem shared_unique (h : |inner ℝ a₁.u a₂.u| < 1)
    (a : a₁.foot x = x) (b : a₂.foot x = x)
    (c : a₁.foot y = y) (d : a₂.foot y = y) : x = y := by
  have g (i : Site R3) (e : i.foot x = x) (f : i.foot y = y) :
      x-y = inner ℝ i.u (x-y) • i.u := by
    conv_lhs => rw [← e,← f]
    simp only [Site.foot,Site.atStation,Site.station,inner_sub_right,sub_smul]
    abel
  have e := g a₁ a c
  have f := g a₂ b d
  let k := inner ℝ a₁.u a₂.u
  have r : inner ℝ a₁.u (x-y) = inner ℝ a₂.u (x-y) * k := by
    conv_lhs => rw [f,real_inner_smul_right]
  have s : inner ℝ a₂.u (x-y) = inner ℝ a₁.u (x-y) * k := by
    conv_lhs => rw [e,real_inner_smul_right,real_inner_comm a₁.u a₂.u]
  have z : inner ℝ a₁.u (x-y) * (1-k^2) = 0 := by
    rw [s] at r
    linear_combination r
  have u := (mul_eq_zero.mp z).resolve_right (angle_gap h).ne'
  exact sub_eq_zero.mp (by rw [e,u,zero_smul])

theorem Distinct.contact (h : Distinct L) (ne : i ≠ j)
    (a : (L i).foot x = (L j).foot x) (b : (L i).foot y = (L j).foot y) :
    (L i).foot x = (L i).foot y :=
  shared_unique (h i j ne _ a) (foot_self _ _) (by rw [a,foot_self])
    (foot_self _ _) (by rw [b,foot_self])

theorem normals (h : |inner ℝ a₁.u a₂.u| < 1) {u : R3} (ne : u ≠ 0)
    (p : inner ℝ a₁.u u = 0) (q : inner ℝ a₂.u u = 0)
    (r : inner ℝ a₁.u v = 0) (s : inner ℝ a₂.u v = 0) :
    ∃ t : ℝ, v = t • u := by
  let A := (innerSL ℝ a₁.u).prod ((innerSL ℝ a₂.u).prod (innerSL ℝ u))
  have g : inner ℝ u u ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr ne)
  have onto : Function.Surjective A.toLinearMap := by
    rintro ⟨a,b,c⟩
    let k := inner ℝ a₁.u a₂.u
    let t := (b-a*k)/(1-k^2)
    have f : t*(1-k^2) = b-a*k := div_mul_cancel₀ _ (angle_gap h).ne'
    refine ⟨(a-t*k) • a₁.u + t • a₂.u + (c/inner ℝ u u) • u,?_⟩
    simp only [A,ContinuousLinearMap.coe_coe,ContinuousLinearMap.prod_apply,innerSL_apply_apply,
      inner_add_right,real_inner_smul_right,Site.direction_sq,
      real_inner_comm a₁.u a₂.u,real_inner_comm a₁.u u,real_inner_comm a₂.u u,p,q,
      div_mul_cancel₀ _ g,mul_zero,add_zero,zero_add,mul_one]
    unfold k at *
    exact Prod.ext (by ring) (Prod.ext (by linear_combination f) rfl)
  have rank : Module.finrank ℝ R3 = Module.finrank ℝ Z := by simp [Z,Module.finrank_prod]
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank).mpr onto
  refine ⟨inner ℝ u v / inner ℝ u u,inj ?_⟩
  simp only [A,ContinuousLinearMap.coe_coe,ContinuousLinearMap.prod_apply,innerSL_apply_apply,
    real_inner_smul_right,p,q,r,s,div_mul_cancel₀ _ g,mul_zero]

end Voronoi.Arbitrary
