import Voronoi.Early.Local

/-!
# A mark with two observed cells
-/

namespace Voronoi.Early

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Copies SpatialTree TwoScales
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i : Finset S.label} {x y u v z : S.label}
variable {O : R3} {L R a b : ℝ} {D n q k m h B : ℕ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {P Q : Node f} {w : Node f → ℕ}
variable {F G : S.label → S.label → Prop} {V : Motion χ}
variable {U : Finset S.label → ℝ} {l : Finset S.label → S.label → S.label → ℝ}
variable {good : Finset S.label → S.label → S.label → Prop}

structure Visit (S : Sample R3 χ) {X : Finset R3} (f : SpatialTree.Levels X)
    (U : Finset S.label → ℝ) (l : Finset S.label → S.label → S.label → ℝ)
    (good : Finset S.label → S.label → S.label → Prop) (x y : S.label) where
  mark : Finset S.label
  top : Node f
  base : Node f
  below : top ≤ base
  bound : U mark ≤ 32*top.radius
  data : Entry S mark x y 32 (l mark x y) base
  law : good mark x y

namespace Visit
variable (p : Visit S f U l good x y)

def cell (e : Bool) := if e then p.top else p.base

def stays (O : R3) := Close S O (l p.mark x y) p.mark x y

theorem on_path (e) : p.top ≤ p.cell e ∧ p.cell e ≤ p.base := by
  cases e
  · exact ⟨p.below,le_rfl⟩
  exact ⟨le_rfl,p.below⟩

theorem local_cell (c : p.stays O) (e) : dist (p.cell e).center O ≤ 64*(p.cell e).radius :=
  localize p.data (p.on_path e).2 c

theorem seen (c : p.stays O) (b₀ : p.base.radius ∈ Set.Icc a b) :
    Seen S O a b 32 (l p.mark x y) p.mark x y := by
  refine ⟨p.data.hit,p.data.chord,?_⟩
  intro z e
  obtain ⟨d,r,_⟩ := p.data.near z e
  have pos := p.base.pos
  exact ⟨by linarith only [r,b₀.2,pos],
    by linarith only [d,b₀.1,pos,dist_nonneg (x:=S.Q p.mark z) (y:=O)],
    by linarith only [near p.data c z e,b₀.2,d,pos]⟩

end Visit

end
end Voronoi.Early
