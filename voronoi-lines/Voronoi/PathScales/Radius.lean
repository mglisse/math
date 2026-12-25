import Voronoi.PathScales.Bills

/-!
# Using the one band theorem inside overlapping paths
-/

namespace Voronoi.PathScales

open Finset Exponent Exponent.Count Nearest Budget Orders Short Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k q j : ℕ} {S : Sample R3 (some d)}
variable {C K G H R : ℝ} {a f g : ℕ → ℕ}
variable {γ : Type} {name : S.label → S.label → γ} {π₀ : γ → S.label}
variable {P₀ : S.label → S.label → Prop} {marks : Finset S.label → Finset γ}
variable {S₀ : Finset R3} {p : SpatialTree.Levels S₀} {u v : ↥S.M → SpatialTree.Node p}

open Transverse TwoScales

theorem valid : Guard.Bound (χ:=some d) (Subsets.Valid in_band) (Rate .height 1) := by
  obtain ⟨f,s,r⟩ := RadiusBand.samples (some d)
  refine ⟨f,s,?_⟩
  rintro S ⟨c,h⟩
  apply r S (show 0 < (2:ℝ)^c by positivity)
  intro i m
  obtain ⟨x,l⟩ := card_pos.mp (by rw [S.s.size i m]; omega)
  have z := h i m x l
  rwa [(S.s.mark i m).radius x l] at z

theorem radius (d : ℕ) : ∃ f, Rate .height 1 f ∧ ∀ S : Sample R3 (some d),
    Hulls.Projects S (tagAt S) (f (levels S.n)) := by
  obtain ⟨v,p,t⟩ := bills (d:=d) (P:=in_band) stable valid
  refine ⟨_,p.add (Rate.const 1),?_⟩
  intro S
  refine Subsets.projects t ?_
  intro i m T s _ x h
  change ‖(S.L x).residual (S.X i)‖ ∈ Set.Icc ((2:ℝ)^Dyadic.idx (S.r i)) _
  rw [(S.s.mark i m).radius x (s h)]
  exact Dyadic.band (S.positive_r i m) rfl

end
end Voronoi.PathScales
