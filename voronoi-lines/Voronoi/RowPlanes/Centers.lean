import Voronoi.RowPlanes.Split
import Voronoi.Early.Inner

/-!
# Both contacts lie near the reference point of a row
-/

namespace Voronoi.RowPlanes

open Finset SpatialTree Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Copies TwoScales Early RowScales
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i : Finset S.label} {x y u v z : S.label}
variable {O : R3} {L R a b : ℝ} {D n q k m h B : ℕ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {P Q : Node f} {w : Node f → ℕ}
variable {F G : S.label → S.label → Prop} {V : Motion χ}
variable {U : Finset S.label → ℝ} {l : Finset S.label → S.label → S.label → ℝ}
variable {good : Finset S.label → S.label → S.label → Prop}

variable {r : Rows S f U l good F n} {s : Rows S f U l good G m}

variable {p : Early.Visit S f U l good x y}

def cells (r : Rows S f U l good F n) (i : Fin n) (z : Edge F × Bool) :=
  (r i z.1).cell z.2

theorem close (r : Rows S f U l good F n) (i : Fin n) (e : Edge F)
    (v : z = e.val.1 ∨ z = e.val.2) : Close (cells r i) (S.Q (r i e).mark z) := by
  obtain ⟨_,u,d⟩ := (r i e).data.near z v
  refine ⟨(e,false),?_⟩
  change dist _ (r i e).base.center ≤ 48*(r i e).base.radius
  linarith only [u,d]

theorem same_row (r : Rows S f U l good F n) (i : Fin n) (e e' : Edge F)
    (v : z = e.val.1 ∨ z = e.val.2) :
    dist (S.Q (r i e).mark z) (S.Q (r i e').mark e'.val.1) ≤ 160*scale (cells r i) :=
  (close r i e v).cover (close r i e' (.inl rfl))

theorem ring (p : Early.Visit S f U l good x y)
    (d : size O p.base ∈ Set.Icc a b) :
    Seen S O a b 32 (l p.mark x y) p.mark x y := by
  refine ⟨p.data.hit,p.data.chord,?_⟩
  intro z e
  obtain ⟨r,s,t⟩ := p.data.near z e
  obtain ⟨h,k⟩ := max_le_iff.mp d.2
  refine ⟨by linarith only [s,k,p.base.pos],?_,?_⟩
  · rcases le_max_iff.mp d.1 with h|h
    · linarith only [h,t,dist_comm (S.Q p.mark z) p.base.center,
        dist_triangle p.base.center (S.Q p.mark z) O]
    linarith only [h,r,p.base.pos,dist_nonneg (x:=S.Q p.mark z) (y:=O)]
  linarith only [h,t,dist_triangle (S.Q p.mark z) p.base.center O]

end
end Voronoi.RowPlanes
