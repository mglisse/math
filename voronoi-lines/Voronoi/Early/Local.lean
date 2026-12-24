import Voronoi.Strips.Reverse
import Voronoi.Powers.Rings
import Voronoi.TwoScales.Entries

/-!
# A short contact keeps both endpoints of the path near the center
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

def Close (S : Sample R3 χ) (O : R3) (L : ℝ) (i : Finset S.label) (x y : S.label) :=
  ∃ z, (z = x ∨ z = y) ∧ TwoScales.Small S O L i z

theorem localize (t : Entry S i x y 32 L Q) (j : P ≤ Q) (c : Close S O L i x y) :
    dist P.center O ≤ 64*P.radius := by
  obtain ⟨z,e,h⟩ := c
  obtain ⟨_,u,v⟩ := t.near z e
  have b : Q.radius ≤ P.radius := f.strict.monotone (Node.higher j)
  have a : dist P.center Q.center ≤ 2*P.radius := Node.close j
  unfold TwoScales.Small at h
  linarith only [h,u,v,b,a,dist_triangle P.center Q.center O,P.pos,
    dist_triangle_left Q.center O (S.Q i z),dist_comm (S.Q i z) O,dist_comm (S.Q i z) Q.center]

theorem near (t : Entry S i x y 32 L Q) (c : Close S O L i x y)
    (z) (e : z = x ∨ z = y) :
    dist (S.Q i z) O ≤ 2*L := by
  obtain ⟨u,v,h⟩ := c
  have pos := (ShortPairs.length_pos t.hit).trans_le t.chord
  have g : dist (S.Q i z) (S.Q i u) ≤ L := by
    rcases v with rfl|rfl <;> rcases e with rfl|rfl
    · simpa only [dist_self] using pos.le
    · rw [dist_eq_norm]; exact t.chord
    · rw [dist_comm,dist_eq_norm]; exact t.chord
    simpa only [dist_self] using pos.le
  unfold TwoScales.Small at h
  linarith only [h,pos,g,dist_triangle (S.Q i z) (S.Q i u) O]

end
end Voronoi.Early
