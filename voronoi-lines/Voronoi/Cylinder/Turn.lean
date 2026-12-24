import Voronoi.Cylinder.Mesh
import Voronoi.Exponent.NormalGroups

/-!
# A spherical turn and the slope of its normal
-/

namespace Voronoi.Cylinder

open Finset Exponent Departure Reach
open Axial (view)
open Nearest Height
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j k : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f g : Frame R3} {L L' : ι → Site R3} {Z : ι → R3} 
variable {n m q l : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {s t x y r w A H K B D U R M S ε δ θ η ρ σ α β τ γ : ℝ}
variable {X Y O Q N T W p u v : R3}
variable {C : Gauge} {G : ι → ι → Prop} {u₀ v₀ : Fin n}

/-- The measured turn is the distance of the first unit normal from N. -/
structure Sphere (V : Finset ι) (L : ι → Site R3) (O N : R3) (S : ℝ)
    (a b : ι) (ε : ℝ) (X : R3) (r θ : ℝ) : Prop where
  pos : 0 < r
  length : ‖(L a).residual X‖ = r
  turn : dist ((L a).normal X r) N = θ
  reach : r*θ ≤ S
  pin : ‖(L a).foot X-O‖ ≤ S
  product : S*‖(L b).foot X-(L a).foot X‖ ≤ ε*(r*θ)^2
  tie : (L b).score X = (L a).score X
  strict : ∀ i ∈ V, i ≠ a → i ≠ b → (L i).score X < (L a).score X

def Across (V : Finset ι) (L : ι → Site R3) (O N : R3) (S : ℝ)
    (a b : ι) (ε A B : ℝ) :=
  ∃ X r θ, Sphere V L O N S a b ε X r θ ∧ θ ∈ Set.Icc A B

theorem measure (unit : ‖N‖ = 1) (pr : 0 < r) (pt : 0 < θ) (tiny : θ ≤ 1/2)
    (len : ‖Y‖ = r) (dist : ‖Y-r • N‖ = r*θ) :
    0 < z N Y ∧ r*θ ≤ 2*‖h N Y‖ ∧ ‖h N Y‖ ≤ r*θ ∧
      θ/4 ≤ Polar.slope N Y ∧ Polar.slope N Y ≤ 2*θ := by
  have high := mul_le_mul_of_nonneg_left tiny pr.le
  have a := abs_le.mp (Grouping.offset_height unit Y r)
  have low : 0 < z N Y := by linarith only [a.1,dist,high,pr]
  have wide := Grouping.horizontal_lower unit pr len (by linarith only [dist,high,pr])
  have small := Grouping.offset_horizontal unit Y r
  rw [dist] at wide small a
  exact ⟨low,wide,small,(le_div_iff₀ low).mpr
    (by linarith only [wide,mul_le_mul_of_nonneg_left a.2 pt.le,
      mul_le_mul_of_nonneg_right high pt.le,mul_pos pr pt]),
    (div_le_iff₀ low).mpr (by linarith only [small,mul_le_mul_of_nonneg_left a.1 pt.le,
      mul_le_mul_of_nonneg_right high pt.le])⟩

/-- Keep the measured contact as the reference point. This allows
one frame to be fixed before realizing all strict comparisons. -/
theorem Sphere.step (w : Sphere V L O N S a b (C.ε/16) X r θ)
    (m : θ ∈ Set.Icc A B) (unit : ‖N‖ = 1) (pa : 0 < A) (high : 2*B ≤ C.ε) :
    Witness V L O N (2*S) a b C.ε X ((L a).foot X) ∧
      Polar.slope N ((L a).residual X) ∈ Set.Icc (A/4) (2*B) := by
  let Q := (L a).foot X
  let J := ‖h N (X-Q)‖
  let d := ‖(L b).foot X-Q‖
  have pt := pa.trans_le m.1
  have pr := w.pos
  have pw := mul_pos pr pt
  have ps := pw.trans_le w.reach
  obtain ⟨up,wide,narrow,lo,hi⟩ :=
    measure unit pr pt (by linarith only [m.2,high,C.tiny]) w.length
      ((Site.normal_offset _ _ _ pr).trans (congrArg (fun t => r*t) w.turn))
  change θ/4 ≤ Polar.slope N (X-Q) at lo
  change Polar.slope N (X-Q) ≤ 2*θ at hi
  change r*θ ≤ 2*J at wide
  change J ≤ r*θ at narrow
  have short : d ≤ C.ε*J := by
    have e : d ≤ C.ε/16*(r*θ) := by
      apply le_of_mul_le_mul_left _ pw
      have z : S*d ≤ C.ε/16*(r*θ)^2 := w.product
      linarith only [z,mul_le_mul_of_nonneg_right w.reach (show 0 ≤ d from norm_nonneg _)]
    linarith only [e,mul_le_mul_of_nonneg_left wide C.pos.le,mul_pos C.pos pw]
  refine ⟨⟨⟨up,(by linarith only [lo,pt]),(by linarith only [hi,m.2,high]),?_,by simp,
    w.tie,by simp⟩,?_,by linarith only [w.pin,ps],?_,?_,w.strict⟩,?_,?_⟩
  · intro i e
    rcases e with rfl|rfl
    · rw [dist_self]
      exact mul_nonneg C.pos.le (norm_nonneg _)
    · rw [dist_eq_norm]
      exact short
  · change J ≤ 2*S
    linarith only [narrow,w.reach,ps]
  · have l : d ≤ S := short.trans ((mul_le_mul_of_nonneg_left narrow C.pos.le).trans
      ((mul_le_of_le_one_left pw.le (by linarith only [C.tiny])).trans w.reach))
    exact (norm_sub_le_norm_sub_add_norm_sub _ Q _).trans (by
      change d + ‖(L a).foot X-O‖ ≤ _
      linarith only [l,w.pin])
  · change 2*S*d ≤ C.ε*J^2
    have z : S*d ≤ C.ε/16*(r*θ)^2 := w.product
    linarith only [z,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pw.le wide 2) C.pos.le,
      mul_nonneg C.pos.le (sq_nonneg J)]
  · exact (div_le_div_of_nonneg_right m.1 (by norm_num : (0:ℝ) ≤ 4)).trans lo
  · exact hi.trans (mul_le_mul_of_nonneg_left m.2 (by norm_num))

theorem Across.step (w₀ : Across V L O N S a b (C.ε/16) A B) (unit : ‖N‖ = 1)
    (pa : 0 < A) (high : 2*B ≤ C.ε) :
    Step V L O N (2*S) a b C.ε (A/4) (2*B) := by
  obtain ⟨X,r,θ,w,m⟩ := w₀
  exact ⟨X,_,w.step m unit pa high⟩

end
end Voronoi.Cylinder
