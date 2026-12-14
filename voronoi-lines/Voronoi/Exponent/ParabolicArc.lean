import Voronoi.Exponent.ParabolicHeight
import Voronoi.Exponent.ArcSeparated

/-!
# A common angular and height window supplies the short arc

The horizontal distance is t = (1+h)B, with 0 ≤ h ≤ 1 and A = B²/H.
The estimate in the new coordinates is uniform on the entire span.
-/

namespace Voronoi.Exponent.Mixed

open Height Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {N X v w : E} {G H t L K ξ P G₀ σ δ y : ℝ} {u : Units E}

noncomputable def base (u : Units E) (w : E) (G₀ : ℝ) :=
  w + (G₀ - u.base/u.A) • u.s.N

noncomputable def tangent (N w : E) (G₀ : ℝ) := w + (2*G₀) • N
noncomputable def bend (N : E) (G₀ : ℝ) := G₀ • N
noncomputable def center (u : Units E) (w : E) (G₀ : ℝ) := u.B • w + (u.A*G₀) • u.s.N

theorem at_center (u : Units E) (w : E) (G₀ : ℝ)
    (scale : u.A = u.B^2/H) (ph : 0 < H) (unit : ‖w‖ = 1) (flat : z u.s.N w = 0) :
    Polar u.s.N (center u w G₀) w u.B H G₀ := by
  refine ⟨u.s.unit,unit,u.pb,ph,?_,?_⟩
  · have a : h u.s.N w = w := by simp [horizontal,flat]
    have b : h u.s.N u.s.N = 0 := by
      simp [horizontal,alt,u.s.unit]
    rw [center,map_add,map_smul,map_smul,a,b,smul_zero,add_zero]
  · have a : z u.s.N u.s.N = 1 := by simp [alt,u.s.unit]
    rw [center,map_add,map_smul,map_smul,flat,a,smul_zero,zero_add,smul_eq_mul,mul_one,scale]

theorem Polar.query (p : Polar u.s.N X v t H G) (scale : u.A = u.B^2/H)
    (eq : t = (1+y)*u.B) :
    u.query X = (1+y) • v + ((1+y)^2*G-u.base/u.A) • u.s.N := by
  rw [u.coordinates,p.hor,p.height,eq,smul_smul]
  have pb := u.pb
  have ph := p.ph
  have e : u.B⁻¹*((1+y)*u.B) = 1+y := by field_simp
  have d : (((1+y)*u.B)^2 / H * G - u.base)/u.A = (1+y)^2*G - u.base/u.A := by
    rw [scale]
    field_simp
  rw [e,d]

theorem query_center (u : Units E) (w : E) (G₀ : ℝ)
    (scale : u.A = u.B^2/H) (ph : 0 < H) (unit : ‖w‖ = 1) (flat : z u.s.N w = 0) :
    u.query (center u w G₀) = base u w G₀ := by
  simpa only [add_zero,one_smul,one_pow,one_mul,base] using
    (at_center u w G₀ scale ph unit flat).query (u:=u) (y:=0) scale (by ring)

theorem Polar.arc (p : Polar u.s.N X v t H G) (scale : u.A = u.B^2/H)
    (eq : t = (1+y)*u.B) (lo : 0 ≤ y) (hi : y ≤ 1)
    (angle : ‖v-w‖ ≤ ξ) (height : |G-G₀| ≤ δ) :
    Arc (base u w G₀) (tangent u.s.N w G₀) (bend u.s.N G₀) (u.query X) y (2*ξ+4*δ) := by
  have split : u.query X -
      (base u w G₀ + y • tangent u.s.N w G₀ + y^2 • bend u.s.N G₀) =
      (1+y) • (v-w) + ((1+y)^2*(G-G₀)) • u.s.N := by
    rw [p.query scale eq,base,tangent,bend]
    module
  unfold Arc
  rw [split]
  refine (norm_add_le _ _).trans ?_
  have p : 0 ≤ 1+y := by linarith
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_nonneg p,
    abs_of_nonneg (sq_nonneg _),u.s.unit,mul_one]
  exact add_le_add (mul_le_mul (by linarith) angle (norm_nonneg _) (by norm_num))
    (mul_le_mul (by nlinarith only [lo,hi]) height (abs_nonneg _) (by norm_num))

variable {α β ι : Type*} {A : α → Site E} {B : β → Site E} {i : α} {j : β}

structure Win (A : α → Site E) (B : β → Site E) (i : α) (j : β) (X : E) : Prop where
  tie : (A i).score X = (B j).score X
  left : ∀ k, i ≠ k → (A k).score X < (A i).score X
  right : ∀ k, j ≠ k → (B k).score X < (B j).score X

theorem Win.transfer (p : Win A B i j X) (u : Units E) :
    Both u.s (u.site ∘ A) (u.site ∘ B) i j (u.query X) :=
  ⟨(u.tie _ _ _).mpr p.tie,fun k ne => (u.win _ _ _).mpr (p.left k ne),
    fun k ne => (u.win _ _ _).mpr (p.right k ne)⟩

/-- The window at constant horizontal distance is all the geometric
selection needed before the local test. -/
def WindowWin (A : α → Site E) (B : β → Site E) (i : α) (j : β)
    (N w : E) (t H G₀ ξ δ : ℝ) : Prop :=
  ∃ (X v : E) (G : ℝ), Polar N X v t H G ∧ ‖v-w‖ ≤ ξ ∧ |G-G₀| ≤ δ ∧ Win A B i j X

theorem interval_to_arc {V : Finset ι} {l : ι → α} {m : ι → β}
    {n : ℕ} {a : ℕ → ℝ} (scale : u.A = u.B^2/H)
    (usedLeft : ∀ i, ∃ z ∈ V, l z = i) (usedRight : ∀ i, ∃ z ∈ V, m z = i)
    (wins : ∀ t ∈ Set.Icc u.B (2*u.B), ∀ z ∈ V,
      WindowWin A B (l z) (m z) u.s.N w t H G₀ ξ δ)
    (small : 2*ξ+4*δ ≤ σ) (low : ∀ i, 0 < a i) (high : ∀ i, a i ≤ 1) :
    BipartiteWins u.s (base u w G₀) (tangent u.s.N w G₀) (bend u.s.N G₀)
      (u.site ∘ A) (u.site ∘ B) V l m n σ a := by
  have atY (y : ℝ) (lo : 0 ≤ y) (hi : y ≤ 1) (z : ι) (hz : z ∈ V) :
      ∃ Y, Arc (base u w G₀) (tangent u.s.N w G₀) (bend u.s.N G₀) Y y σ ∧
        Both u.s (u.site ∘ A) (u.site ∘ B) (l z) (m z) Y := by
    have mem : (1+y)*u.B ∈ Set.Icc u.B (2*u.B) :=
      ⟨le_mul_of_one_le_left u.pb.le (by linarith),mul_le_mul_of_nonneg_right
        (by linarith) u.pb.le⟩
    obtain ⟨X,v,G,p,angle,ht,win⟩ := wins _ mem _ hz
    exact ⟨u.query X,(p.arc scale rfl lo hi angle ht).trans small,win.transfer u⟩
  refine ⟨usedLeft,usedRight,?_,fun i _ => atY _ (low i).le (high i)⟩
  intro z hz
  obtain ⟨Y,good,win⟩ := atY 0 le_rfl zero_le_one z hz
  exact ⟨Y,by simpa [Arc] using good,win⟩

end Voronoi.Exponent.Mixed
