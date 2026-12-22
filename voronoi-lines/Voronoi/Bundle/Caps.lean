import Voronoi.Bundle.Align
import Voronoi.Exponent.GroupNet

/-!
# Covering a band of directions with bounded overlap at each line
-/

namespace Voronoi.Bundle

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N T X Y U V : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {f : ℕ → ℕ} {w : Finset S.label → ℝ}

theorem patch_cover (p : 0 < a) (F : Finset R3) :
    ∃ (T : Finset R3) (z : R3 → R3), T ⊆ F ∧ Spatial.Spaced T 2 a ∧
      ∀ x ∈ F, z x ∈ T ∧ dist x (z x) ≤ a := by
  let w := fun _ : R3 => 1000*a
  have t : Grouping.Spacing F id w w := by
    refine ⟨fun _ _ => by unfold w; positivity,fun _ _ => le_rfl,
      fun _ _ _ _ => le_add_of_nonneg_right dist_nonneg,?_⟩
    intro x _ y _ h _
    unfold w at *
    linarith only [h,p]
  obtain ⟨T,g,b⟩ := t.centers (Subset.refl F)
  refine ⟨T,g,b.center,?_,fun x h => ⟨b.chosen x h,?_⟩⟩
  · intro U u n
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < U.card by omega)
    have h : 1000*a/2000 ≤ dist x y := b.sep x (u hx) y (u hy) ne
    linarith only [p,h,Spatial.dist_le hx hy]
  have h : dist x (g x) ≤ 1000*a/1000 := b.close x h
  linarith only [h]

theorem near_caps {T : Finset R3} (p : 0 < a) (pack : Spatial.Packing R3 4 n)
    (step : Spatial.Spaced T 2 a) (U : R3) :
    (T.filter (fun N => gap U N ≤ 4*a)).card ≤ 4*n := by
  let F (V : R3) := T.filter (fun N => dist N V ≤ 4*a)
  have size (V : R3) : (F V).card ≤ n*2 := by
    exact pack 2 a p V (F V) (fun _ m => (mem_filter.mp m).2)
      (fun B m => step B (m.trans (filter_subset _ _)))
  have sub : T.filter (fun N => gap U N ≤ 4*a) ⊆ F U ∪ F (-U) := by
    intro N m
    obtain ⟨l,h⟩ := mem_filter.mp m
    rcases min_le_iff.mp h with e|e
    · exact mem_union_left _ (mem_filter.mpr ⟨l,(dist_comm N U).le.trans e⟩)
    apply mem_union_right
    refine mem_filter.mpr ⟨l,?_⟩
    rw [dist_comm,← dist_neg_neg,neg_neg]
    exact e
  have b := (card_le_card sub).trans (card_union_le _ _)
  have := size U
  have := size (-U)
  omega

end
end Voronoi.Bundle
