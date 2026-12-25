import Voronoi.TripleLists.Filter

/-!
# The only remaining test is on oriented triples
-/

namespace Voronoi.TripleLists

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths ShortPairs Needle Tier
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ}
variable {d n b h k : ℕ} {J K η δ H G c A ε : ℝ}
variable {p : Plot.Parameters (some d)}

theorem patterns (sm : c ≤ 1/2) (pk : 2 ≤ K) (z : Guard.Bound (χ:=χ) (Input c J A K n) (Rate .height 1)) :
    Guard.Bound (χ:=χ) (Last n K c J A) (Rate .height 1) := by
  obtain ⟨f,s,y⟩ := z
  refine ⟨_,(Rate.const 64).mul s,Guard.Pays.layers (f:=f) y (fun _ => 64) ?_⟩
  rintro S ⟨⟨d,a,t,U,g,b,l⟩,h⟩
  obtain ⟨R,v⟩ := roles h g sm pk
  let k := pattern S R
  refine ⟨_,k,(card_le_univ _).trans ?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin]
    have s : S.k + 2 ≤ 4 := Nat.add_le_add_right S.small 2
    exact (Nat.mul_le_mul s (Nat.mul_le_mul s s)).trans (by decide : 4*(4*4) ≤ 64)
  intro i _
  have j : (S.piece k i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  exact ⟨a,t,R,g.sub j,⟨U,b.unit,fun _ m => b.near _ (j m)⟩,
    fun _ m => l _ (j m),h.sub j,v.sub j,fun _ x _ y =>
      (mem_fiber.mp x).2.trans (mem_fiber.mp y).2.symm⟩

theorem reduce (p : Rising.Units P c ε η J 1)
    (a : 0 < A) (k : 1 ≤ K) (l : 1 ≤ n) (b : Guard.Bound (χ:=χ) (Last n K c J A) (Rate .height 1)) :
    Guard.Bound (χ:=χ) Needle.Three (Rate .height 1) := by
  obtain ⟨B,u,z,w⟩ := PowerBand.reduce_cost (χ:=χ) p.toSetup
  obtain ⟨f,s,h⟩ := large a (filter l k b)
  exact ⟨_,(Tier.Rate.const 2).mul (((Tier.Rate.const B).mul s).add z),w (f:=f) Three.stable h⟩

end
end Voronoi.TripleLists
