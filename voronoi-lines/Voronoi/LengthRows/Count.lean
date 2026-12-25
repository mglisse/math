import Voronoi.LengthRows.Units

/-!
# A single exponential under the power condition on chord lengths
-/

namespace Voronoi.LengthRows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Tier Precision Powers Lengths
open scoped Classical
noncomputable section

variable {d n m b h L J k q j : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a f g : ℕ → ℕ}
variable {P : Angles (some d)} {χ : Option ℕ}

theorem exposed (d : ℕ) :
    ∃ f, Rate .height 1 f ∧ ∀ (S : Sample R3 (some d)) p, Lengths.Cost p S →
      S.M.card ≤ (support S.M).card * (p*f (levels S.n)) := by
  obtain ⟨δ,H,G,w,v⟩ := StationRows.setup
  obtain ⟨b,J,cfg⟩ := v d
  obtain ⟨P,_⟩ := Interleave.angles (some d)
  obtain ⟨c,ε,η,R,pc,z,tiny⟩ := LengthRows.units P w
  obtain ⟨f,s,y⟩ := framed cfg pc z tiny
  obtain ⟨B,u,b,r⟩ := PowerBand.reduce_cost (χ:=some d) z.toSetup
  refine ⟨_,(Rate.const 2).mul (((Rate.const B).mul s).add b),?_⟩
  rintro S _ ⟨n,rfl,h⟩
  have z := r (Lengths.stable n) (y n) S h
  refine z.trans (Nat.mul_le_mul_left _ ?_)
  exact (Nat.mul_le_mul_left 2 (Nat.add_le_add_left
    (Nat.le_mul_of_pos_left (u (levels S.n)) (Lengths.fee_pos n)) _)).trans_eq (by ring)

theorem count (χ : Option ℕ) :
    ∃ f, Rate .height 1 f ∧ ∀ (S : Sample R3 χ) p, Lengths.Cost p S →
      S.M.card ≤ (support S.M).card * (p*f (levels S.n)) := by
  cases χ with
  | some d => exact exposed d
  | none =>
    obtain ⟨f,v,s⟩ := exposed 0
    refine ⟨f,v,?_⟩
    rintro S _ ⟨n,rfl,h⟩
    exact s (recorded S) _ ⟨n,rfl,fun i m =>
      ⟨(h i m).1,fun _ _ l => (h i m).2 _ _ ⟨l.mem,l.left,l.right,l.ne⟩⟩⟩

end
end Voronoi.LengthRows
