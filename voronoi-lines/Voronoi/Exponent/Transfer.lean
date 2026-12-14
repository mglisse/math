import Voronoi.Exponent.ScaleGroup

/-!
# Transporting separated intervals to a query chart

The center of the new chart annuli may be any one witness from
the first annulus, chosen before coding in the new coordinates.
-/

namespace Voronoi.Exponent.NearFoot

open Set Finset Count Height Nearest
open scoped Classical

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {N M X Y : E} {i j : Finset S.label} {x y : S.label}
variable {α β K H C t d r δ η ε θ γ μ : ℝ} {q n b : ℕ}

variable {o : Finset S.label} {u : Node S N} {κ ζ : ℝ} {A : Annuli n κ}
variable {F : S.label → S.label → Prop} {D l m L : ℕ} {a c : Fin (S.k+2)}

variable {s : Scale E} {J R : ℝ} {B : Annuli (n+1) κ}

noncomputable def transfer (B : Annuli (n+1) κ) (pd : 0 < d) (big : 4 ≤ C)
    (pj : 0 < J) (gap : 2*C*J ≤ κ) : Annuli n J where
  core := 4*B.hi 0/d
  lo k := B.lo k.succ/2/d
  hi k := C*B.hi k.succ/d
  core_pos := div_pos (mul_pos (by norm_num) (B.hi_pos _)) pd
  lo_pos _ := div_pos (half_pos (B.lo_pos _)) pd
  valid k := by
    refine div_le_div_of_nonneg_right ?_ pd.le
    linarith only [B.valid k.succ,B.hi_pos k.succ,
      mul_le_mul_of_nonneg_right big (B.hi_pos k.succ).le]
  near k := by
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ pd.le
    linarith only [B.gaps (Fin.succ_pos k),mul_le_mul_of_nonneg_right gap (B.hi_pos 0).le,
      mul_le_mul_of_nonneg_right big (mul_pos pj (B.hi_pos 0)).le]
  gaps k j h := by
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ pd.le
    linarith only [B.gaps (Fin.succ_lt_succ_iff.mpr h),
      mul_le_mul_of_nonneg_right gap (B.hi_pos k.succ).le]

theorem Node.lower (u : Node S N) (i j) :
    u.radius i-u.radius j ≤ ‖S.W N i-S.W N j‖ := by
  have v := norm_sub_norm_le (S.W N i-u.O) (S.W N j-u.O)
  rwa [sub_sub_sub_cancel_right] at v

theorem inner_outer (gap : 2 ≤ κ) (small : u.radius i ≤ B.hi 0)
    {k : Fin n} (outer : u.radius j ∈ Icc (B.lo k.succ) (B.hi k.succ)) :
    B.lo k.succ/2 ≤ ‖S.W N j-S.W N i‖ ∧ ‖S.W N j-S.W N i‖ ≤ 2*B.hi k.succ := by
  have a : 2*B.hi 0 ≤ B.lo k.succ :=
    (mul_le_mul_of_nonneg_right gap (B.hi_pos _).le).trans (B.gaps (Fin.succ_pos k))
  exact ⟨by linarith only [a,small,outer.1,u.lower j i],
    by linarith only [a,small,outer.1,outer.2,u.diff j i,B.hi_pos 0]⟩

theorem query_distance (s : Scale E) (i j : Finset S.label) :
    ‖S.W s.N j-S.W s.N i‖/s.D ≤ ‖S.Y s j-S.Y s i‖ ∧
    ‖S.Y s j-S.Y s i‖ ≤ ‖S.W s.N j-S.W s.N i‖/s.D + |S.Z s.N j-S.Z s.N i| := by
  rw [Sample.W,Sample.W,Sample.Y,Sample.Y,Sample.Z,Sample.Z,← map_sub,← map_sub,← map_sub]
  exact ⟨s.chart_low _,s.chart_size _⟩

theorem transported (s : Scale E) (ne : s.N = N)
    (gap : 2 ≤ κ) (small : u.radius i ≤ B.hi 0)
    {k : Fin n} (outer : u.radius j ∈ Icc (B.lo k.succ) (B.hi k.succ))
    (lip : |S.Z N j-S.Z N i| * s.D ≤ R*‖S.W N j-S.W N i‖)
    (pr : 0 < R) (cap : 2*(1+R) ≤ C) :
    ‖S.Y s j-S.Y s i‖ ∈ Icc (B.lo k.succ/2/s.D) (C*B.hi k.succ/s.D) := by
  obtain ⟨lo,hi⟩ := inner_outer gap small outer
  have e := query_distance (S:=S) s i j
  rw [ne] at e
  refine ⟨(div_le_div_of_nonneg_right lo s.pos.le).trans e.1,e.2.trans ?_⟩
  rw [le_div_iff₀ s.pos,add_mul,div_mul_cancel₀ _ s.pos.ne']
  linarith only [lip,hi,mul_le_mul_of_nonneg_left hi pr.le,
    mul_le_mul_of_nonneg_right cap (B.hi_pos k.succ).le]

end Voronoi.Exponent.NearFoot
