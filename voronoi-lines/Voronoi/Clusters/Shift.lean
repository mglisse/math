import Voronoi.TwoScales.Bound

/-!
# Translating the short-pair data to the origin of a long-pair test
-/

namespace Voronoi.Clusters

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths Copies SpatialTree
open ShortPairs TwoScales
variable {D₀ : S.label → Prop} {w : Finset S.label → ℝ} {Y₀ : Finset S.label → R3}

theorem moved_side (S : Sample R3 χ) (O : R3) (i : Finset S.label) (x y : S.label) :
    side (S.inUnits O one_pos) i x y = side S i x y := by
  change ((S.L x).inUnits O 1).residual (((S.L y).inUnits O 1).foot (Site.moved O 1 (S.X i))) = _
  rw [Site.inUnits_foot,Site.inUnits_residual,inv_one,one_smul]
  rfl

theorem moved_len (S : Sample R3 χ) (O : R3) (i : Finset S.label) (x y : S.label) :
    ShortPairs.length (S.inUnits O one_pos) i x y = ShortPairs.length S i x y := by
  rw [ShortPairs.length,Bundle.translated_foot,Bundle.translated_foot,sub_sub_sub_cancel_right]
  rfl

theorem shifted (p : ShortPairs.Setup S a t K) (O : R3) :
    ShortPairs.Setup (S.inUnits O one_pos) a t K := by
  refine ⟨⟨p.pa,p.pt,fun i m => (Chords.moved_d S O i).trans (p.size i m),?_⟩,p.big,p.tilt,?_⟩
  · intro i m
    rw [Chords.moved_d]
    obtain ⟨⟨x,h,y,l,d⟩,b⟩ := p.band i m
    refine ⟨⟨x,h,y,l,?_⟩,?_⟩
    · change _ ≤ ‖side (S.inUnits O one_pos) i x y‖
      rw [moved_side]
      exact d
    intro x h y l
    change ‖side (S.inUnits O one_pos) i x y‖ ≤ _
    rw [moved_side]
    exact b x h y l
  intro i m x h j n y l
  rw [Guard.normal_shift,Guard.normal_shift]
  exact p.normals i m x h j n y l

theorem moved_long (b : S.d i ≤ 2*ShortPairs.length S i x y) (O : R3) :
    5*(1/20)*(S.inUnits O one_pos).d i ≤ dist ((S.inUnits O one_pos).Q i x)
      ((S.inUnits O one_pos).Q i y) := by
  rw [Chords.moved_d,Bundle.translated_foot,Bundle.translated_foot,dist_eq_norm,
    sub_sub_sub_cancel_right,norm_sub_rev]
  unfold ShortPairs.length at b
  linarith only [b,norm_nonneg (S.Q i y-S.Q i x)]

end
end Voronoi.Clusters
