import Voronoi.SpotLists.Expense
import Voronoi.FourthGrid.Price

/-!
# Only one exponential for a point list
-/

namespace Voronoi.SpotLists

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Anchors Orders.Space Spots Tickets CellLists
open scoped Classical
noncomputable section

variable {d n m b h L J k q D F B C N : ℕ} {S : Sample R3 (some d)}
variable {ι : Type} {K G ε : ℝ} {a : Bool} {i j : Finset S.label} {u : ι → R3}
variable {I I₁ : Finset (Finset S.label)} {A : Finset R3} {f : Anchors.Grid A}
variable {s : ℕ} {small : s < 4} {flags : ℕ → R3 → Bool}
variable {l : Layout A I (feet S) ε F}
variable {e : Finset S.label → S.label × S.label} {t : Finset S.label → ι}

open Tier

def Paid (d h N : ℕ) :=
  ∃ C L, CellLists.toll C ≤ N ∧ CellLists.load L ≤ N ∧ Bound d h C L

theorem paid (d : ℕ) : Needle.Uniform (Paid d) (Rate .height 1) := by
  obtain ⟨ε,pos,v⟩ := RadialMoves.estimate
  let K := 1000/ε+2
  have k : 1 < K := by
    unfold K
    linarith only [div_pos (by norm_num : (0:ℝ) < 1000) pos]
  have g : 1000 ≤ ε*K := by
    rw [show K = 1000/ε+2 from rfl,mul_add,mul_div_cancel₀ _ pos.ne']
    linarith only [pos]
  obtain ⟨D,s⟩ := Spatial.packing R3 (16^4+2)
  obtain ⟨B,p⟩ := Spatial.packing R3 (64*(64*(8*1+2)^4)^4)
  obtain ⟨m,q⟩ := Spatial.packing R3 (64*(64*(8*(1*(16*K))+2)^4)^4)
  obtain ⟨x,y,a,l,t⟩ := v d (B*2)
  have w : Rate .height 0 (fun h => SpotMoves.length D (x h+1)) :=
    (a.add (.const 1)).mul (.const _)
  have j := FourthGrid.price w B m
  refine ⟨_,CellLists.price j (j.mul l) 1,?_⟩
  intro h N low
  refine ⟨_,_,?_,(Nat.le_add_left ..).trans low,expense s k g p q (t h)⟩
  refine le_trans ?_ ((Nat.le_add_right ..).trans low)
  exact (Nat.le_mul_of_pos_right _ (by decide : 0 < 4)).trans (Nat.le_mul_of_pos_right _
    (by decide : 0 < 2*(1+1)))

end
end Voronoi.SpotLists
