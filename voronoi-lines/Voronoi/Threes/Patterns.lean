import Voronoi.Threes.Reduce
import Voronoi.Needle.Data

/-!
# At most sixty-four choices of roles on a triple
-/

namespace Voronoi.Threes

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
attribute [local instance] Exposure.geometry
open Transverse ContactOrder Breadth Paths
variable {ε : ℝ} {D : ℕ}
open ShortPairs Needle

open Powers Tickets

theorem patterns (sm : c ≤ 1/2) (pk : 2 ≤ K) (z : Guard.Bound (χ:=χ) (Input c J A K n) (Tier.Rate .height 2)) :
    Guard.Bound (χ:=χ) (Last n K c J A) (Tier.Rate .height 2) := by
  refine z.partition 64 ?_
  rintro S ⟨⟨d,a,t,U,g,b,l⟩,h⟩
  obtain ⟨R,v⟩ := roles h g sm pk
  let k := pattern S R
  refine ⟨_,k,(card_le_univ _).trans ?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin]
    have s : S.k + 2 ≤ 4 := Nat.add_le_add_right S.small 2
    exact (Nat.mul_le_mul s (Nat.mul_le_mul s s)).trans (by decide)
  intro i _
  have j : (S.piece k i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  exact ⟨a,t,R,g.sub j,⟨U,b.unit,fun _ m => b.near _ (j m)⟩,
    fun _ m => l _ (j m),h.sub j,v.sub j,fun _ x _ y =>
      (mem_fiber.mp x).2.trans (mem_fiber.mp y).2.symm⟩

end
end Voronoi.Threes
