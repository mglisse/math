import Voronoi.TravelBands.Moves

/-!
# A constant number of groups at each vertex
-/

namespace Voronoi.TravelBands

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Travel ChordSpeed Synchrony OffsetWalks Opposed
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {F : S.label → S.label → Prop}
variable {U : R3} {b n m q h : ℕ} {T A : ℝ} {a : Bool} {σ : Bool → Bool}
variable {x y : S.label} {I J : Finset S.label} {e f : Edges F}
variable {i j : Fin n} {R : Ribbon.Rows S F n}
variable {B : ℕ} {k : Edges F} {V : Motion χ} {s : Fin b → Fin n}
variable {L H : Fin b → ℝ}

def fee (V : Motion χ) (B b h : ℕ) := B*2*V.price b h

theorem groups (V : Motion χ) (pack : Spatial.Packing (R3 × ℝ) 201000000 B)
    (p : Board S T U σ F R) (h : 0 < i.val) (l : i.val+2 ≤ j.val)
    (start : ∀ t, j < s t) (ord : StrictMono s) (m : V.need ≤ b) :
    Sparse univ F q (fee V B b (levels S.n)) := by
  by_cases ne : Nonempty (Edges F)
  case neg => exact Sparse.empty fun x y f => ne ⟨⟨(x,y),f⟩⟩
  have v : i < j := Fin.lt_def.mpr (by omega)
  obtain ⟨A,L,H,u,r⟩ := ranges p v start ord
  exact TravelNet.collect (data p h l r.pos u) pack (group V p h r m)

end
end Voronoi.TravelBands
