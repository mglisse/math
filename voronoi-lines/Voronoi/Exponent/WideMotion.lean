import Voronoi.Exponent.WideGeometry

/-!
# Transferring horizontal directions for large diameters
-/

namespace Voronoi.Exponent.NearFoot

open Set Finset Count Height Nearest
open scoped Classical

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {N M X Y : E} {i j : Finset S.label} {x y : S.label}
variable {α β K H C d r δ η ε θ γ μ : ℝ} {q n b : ℕ}

variable {o : Finset S.label} {u : Node S N} {κ ζ : ℝ} {A : Annuli n κ}
variable {F : S.label → S.label → Prop} {D l m L : ℕ} {a c : Fin (S.k+2)}

open Local
variable {s : Scale E} {J R B : ℝ} {v w : S.label} {T : E}

namespace Node

noncomputable def ray (u : Node S N) (i) := Frame.direction (S.W N i-u.O)

theorem ray_unit (p : 0 < u.radius i) : ‖u.ray i‖ = 1 := Frame.dir_unit p

theorem ray_flat (unit : ‖N‖ = 1) (u : Node S N) (i) : inner ℝ N (u.ray i) = 0 := by
  rw [← alt,ray,Frame.direction,map_smul,map_sub,u.flat,Sample.W,Height.right unit,
    sub_zero,smul_zero]

end Node

theorem along_chart (ne : s.N = N)
    (horizontal : Along (S.W N i) T (S.W N j) r (ε/2))
    (vertical : |S.Z N j-S.Z N i| * s.D ≤ ε/2*r) :
    Along (S.Y s i) T (S.Y s j) (r/s.D) ε := by
  have eq : S.Y s j-S.Y s i-(r/s.D) • T =
      s.D⁻¹ • (S.W N j-S.W N i-r • T)+(S.Z N j-S.Z N i) • N := by
    rw [Sample.Y,Sample.Y,← map_sub,chart_split,ne,map_sub,map_sub,div_eq_inv_mul,
      ← smul_smul,add_sub_right_comm,smul_sub _ _ (r • T)]
    rfl
  unfold Local.Along
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  have unit : ‖N‖ = 1 := ne ▸ s.unit
  rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr s.pos),Real.norm_eq_abs,
    unit,mul_one,← div_eq_inv_mul,← mul_div_assoc,le_div_iff₀ s.pos,add_mul,
    div_mul_cancel₀ _ s.pos.ne']
  unfold Local.Along at horizontal
  linarith only [horizontal,vertical]

namespace Wide

variable (f : Wide ε B R) (gap : 64 ≤ ε^2*κ)
include f gap

theorem strong : 64 ≤ ε*κ := by
  have pk : 0 < κ := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) gap) (sq_nonneg _)
  exact gap.trans (mul_le_mul_of_nonneg_right
    (pow_le_of_le_one f.pos.le f.small (by decide : (2:ℕ) ≠ 0)) pk.le)

theorem outer (t : Prepared S N α θ o) (ne : s.N = N) (eq : s.D = B*d) (pd : 0 < d)
    (g : Row u η d i x y) (a : R*d ≤ S.d i)
    (h : Row u η d j v w) (b : R*d ≤ S.d j)
    (pj : 0 < u.radius j) (sep : κ*u.radius i ≤ u.radius j)
    (dir : ‖u.ray j-T‖ ≤ ε/4) : Along (S.Y s i) T (S.Y s j) (u.radius j/s.D) ε := by
  have pi : 0 ≤ u.radius i := norm_nonneg _
  have small : u.radius i ≤ ε/2/2*u.radius j := by
    linarith only [mul_le_mul_of_nonneg_right (f.strong gap) pi,
      mul_le_mul_of_nonneg_left sep f.pos.le,pi]
  have low : u.radius i ≤ u.radius j := by
    linarith only [small,mul_le_mul_of_nonneg_right f.small pj.le,pj]
  refine along_chart ne (shifted_along pj small (dir.trans_eq (by ring))) ?_
  rw [eq]
  linarith only [f.height t pd g a h b,
    mul_le_mul_of_nonneg_left (u.diff j i) f.pos.le,
    mul_le_mul_of_nonneg_left low f.pos.le]

variable {U : Annuli (n+1) κ}

theorem fine (size : d ≤ s.D) (cap : ∀ k, κ*U.hi k ≤ d)
    (p : 0 < κ/8) (l : 2*4*(κ/8) ≤ κ) :
    Fine (transfer U s.pos (le_refl 4) p l) ε := by
  refine ⟨by linarith only [gap],?_⟩
  intro k
  change 2*(4*U.hi k.succ/s.D) ≤ ε
  rw [← mul_div_assoc,div_le_iff₀ s.pos]
  linarith only [mul_le_mul_of_nonneg_right (f.strong gap) (U.hi_pos k.succ).le,
    mul_le_mul_of_nonneg_left ((cap k.succ).trans size) f.pos.le,U.hi_pos k.succ]

end Wide
end Voronoi.Exponent.NearFoot
