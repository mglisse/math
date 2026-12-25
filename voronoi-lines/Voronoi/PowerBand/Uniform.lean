import Voronoi.PowerBand.Framed

/-!
# A uniform price for every number of nested squares
-/

namespace Voronoi.PowerBand

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Tier Precision Powers
open scoped Classical
noncomputable section

variable {d n m b h L J k q j : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a f g : ℕ → ℕ}
variable {P : Angles (some d)} {χ : Option ℕ}

theorem exposed (d : ℕ) :
    ∃ f, Rate .height 1 f ∧ ∀ (S : Sample R3 (some d)) p, Powers.Cost p S →
      S.M.card ≤ (support S.M).card * (p*f (levels S.n)) := by
  obtain ⟨δ,H,G,w,v⟩ := StationRows.setup
  obtain ⟨b,J,cfg⟩ := v d
  obtain ⟨P,_⟩ := Interleave.angles (some d)
  obtain ⟨c,ε,η,R,pc,z⟩ := units P w
  obtain ⟨f,s,y⟩ := framed cfg pc z
  obtain ⟨B,u,b,r⟩ := reduce_cost (χ:=some d) z.toSetup
  refine ⟨_,(Rate.const 2).mul (((Rate.const B).mul s).add b),?_⟩
  rintro S _ ⟨m,rfl,h⟩
  have g : Guard.Pays (χ:=some d) (Flight.Framed (Powers.Law m) c R) (fun l => (m+1)*f l) := fun T => y T m
  have z := r (Powers.stable m) g S h
  refine z.trans (Nat.mul_le_mul_left _ ?_)
  exact (Nat.mul_le_mul_left 2 (Nat.add_le_add_left
    (Nat.le_mul_of_pos_left (u (levels S.n)) (by omega : 0 < m+1)) _)).trans_eq (by ring)

theorem uniform (χ : Option ℕ) :
    ∃ f, Rate .height 1 f ∧ ∀ (S : Sample R3 χ) p, Powers.Cost p S →
      S.M.card ≤ (support S.M).card * (p*f (levels S.n)) := by
  cases χ with
  | some d => exact exposed d
  | none =>
    obtain ⟨f,v,s⟩ := exposed 0
    refine ⟨f,v,?_⟩
    rintro S _ ⟨m,rfl,b,t⟩
    exact s (recorded S) _ ⟨m,rfl,b,fun _ _ _ l => t.wide ⟨l.mem,l.left,l.right,l.ne⟩,
      t.thin,fun _ _ _ _ u v => t.again ⟨u.mem,u.left,u.right,u.ne⟩
        ⟨v.mem,v.left,v.right,v.ne⟩⟩

end
end Voronoi.PowerBand
