import Voronoi.Scales.Marks

/-!
# Width of the contact data and separation on one line
-/

namespace Voronoi.Scales

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {b d r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {a : ℝ → ℝ} {t : Finset S.label → ℝ} {A₀ : Finset R3} {g : Frame K A₀}
variable {m l₀' : ℕ}

namespace Prepared
variable (p : Prepared S c τ J g t)

def datum (i : Finset S.label) (x : S.label) : Point g :=
  ⟨(S.L x).u,p.all x,S.Q i x,bottom S i • normal S i x⟩

def cloud (i : Finset S.label) : Finset (Point g) := i.image (p.datum i)

theorem normal_gap (e : Guard.band S i = Guard.band S j) (x y : S.label) :
    ‖(p.datum i x).N-(p.datum j y).N‖ = bottom S i*‖normal S i x-normal S j y‖ := by
  have b : bottom S j = bottom S i := congrArg (fun r : ℤ => (2:ℝ)^r) e.symm
  simp only [datum,b,← smul_sub,norm_smul,Real.norm_of_nonneg (bottom_pos S i).le]

theorem nonempty (m : i ∈ S.M) : (p.cloud i).Nonempty := by
  obtain ⟨x,h,_⟩ := (S.s.mark _ m).attained
  exact ⟨_,mem_image_of_mem (p.datum i) h⟩

theorem width_pos (m : i ∈ S.M) : 0 < Spatial.width (p.cloud i) := by
  obtain ⟨x,h,y,u,e⟩ := (S.s.mark _ m).attained
  change dist (S.Q i x) (S.Q i y) = S.d i at e
  have d : 0 < dist (S.Q i x) (S.Q i y) := e.symm ▸ S.positive_d _ m
  have n : p.datum i x ≠ p.datum i y :=
    fun r => dist_pos.mp d (congrArg Point.q r)
  exact (dist_pos.mpr n).trans_le (Spatial.dist_le (mem_image_of_mem _ h) (mem_image_of_mem _ u))

theorem width_le (pc : c ≤ 1) (m : i ∈ S.M) : Spatial.width (p.cloud i) ≤ 32769*t i := by
  have pt := p.pos _ m
  have pa := g.law.pos pt
  apply Spatial.width_le (by positivity)
  intro x u y v
  obtain ⟨x,h,rfl⟩ := mem_image.mp u
  obtain ⟨y,l,rfl⟩ := mem_image.mp v
  refine (Point.spread (x:=p.datum i x) (y:=p.datum i y) (d:=t i) pt (p.equal _ m _ h _ l) ?_ ?_ ?_).trans
    (max_le (by linarith only [pt]) le_rfl)
  · exact (Aspect.span m l h).trans_eq (p.size _ m)
  · change ‖Height.h (S.L x).u (S.Q i x-S.Q i y)‖ ≤ _
    rw [← neg_sub (S.Q i y), map_neg, norm_neg]
    refine (p.toMarks.across m h l).trans ?_
    rw [p.size _ m,diam]
    exact (mul_left_comm _ _ _).le
  rw [p.normal_gap rfl]
  refine (mul_le_mul_of_nonneg_right (radius_ends m).1 (norm_nonneg _)).trans ?_
  rw [same_station m]
  refine (Aspect.span m h l).trans ?_
  rw [p.size _ m,diam]
  exact mul_le_of_le_one_right pt.le (by linarith only [pa,p.small _ m,pc])

theorem on_line (m : i ∈ S.M) (e : Guard.band S i = Guard.band S j) (x : S.label)
    (ps : 0 < s) (b : 1 ≤ B)
    (u : ‖S.Q i x-S.Q j x‖ ≤ B * diam g.a s)
    (v : S.r i*‖normal S i x-normal S j x‖ ≤ B*s) :
    dist (p.datum i x) (p.datum j x) ≤ 32769*(B*s) := by
  refine (Point.same (x:=p.datum i x) (y:=p.datum j x) (d:=B*s) ps rfl ?_ ?_ ?_).trans (max_le ?_ le_rfl)
  · rw [mul_assoc]
    exact u
  · change Height.h (S.L x).u ((S.L x).foot (S.X i)-(S.L x).foot (S.X j)) = 0
    rw [map_sub,Bundle.offset,Bundle.offset,sub_self]
  · rw [p.normal_gap e]
    exact (mul_le_mul_of_nonneg_right (radius_ends m).1 (norm_nonneg _)).trans v
  linarith only [ps,mul_le_mul_of_nonneg_right b ps.le]

end Prepared

end
end Voronoi.Scales
