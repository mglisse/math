import Voronoi.Threes.Broad

/-!
# The remaining tests on triples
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

theorem filter (p : 1 ≤ n) (w : 1 ≤ K) (b : Guard.Bound (χ:=χ) (Last n K c J A) (Tier.Rate .height 2)) :
    Guard.Bound (χ:=χ) (Base c J A) (Tier.Rate .height 2) := by
  let L (S : Sample R3 χ) := Base c J A S ∧ ∀ i ∈ S.M, Needle.Short n S i
  let T (S : Sample R3 χ) := L S ∧ ∀ i ∈ S.M, Close n S i
  have a : Guard.Bound (χ:=χ) T (Tier.Rate .height 2) := by
    apply cut (SoftTests.count w) b
    intro S v
    refine ⟨fun i => ¬Soft.Large S K i,?_,?_⟩
    · intro I j z i m
      have t := v.1.1.1 i (j m)
      exact ⟨not_not.mp (z i m),fun q => (by omega : False).elim⟩
    intro I j z
    exact ⟨v.1.1.sub j,fun _ m => v.1.1.1 _ (j m),
      fun _ m => ⟨(v.1.2 _ (j m)).sub j m,(v.2 _ (j m)).sub j m,z _ m⟩⟩
  have d : Guard.Bound (χ:=χ) L (Tier.Rate .height 2) := by
    apply cut (gaps p) a
    intro S v
    refine ⟨Close n S,?_,fun I j l => ⟨⟨v.1.sub j,fun _ m => (v.2 _ (j m)).sub j m⟩,
      fun _ m => (l _ m).sub j m⟩⟩
    intro I j l i m
    refine ⟨v.1.1 _ (j m),?_⟩
    intro x y g u
    right
    by_contra z
    exact l _ m ⟨x,y,⟨j m,g.left,g.right,g.ne⟩,u,z⟩
  apply cut (lengths n) d
  intro S v
  refine ⟨Needle.Short n S,?_,fun I j l => ⟨v.sub j,fun _ m => (l _ m).sub j m⟩⟩
  intro I j l i m
  refine ⟨v.1 _ (j m),?_⟩
  intro x y g u
  exact le_of_not_gt fun z => l _ m ⟨x,y,⟨j m,g.left,g.right,g.ne⟩,u,z⟩

end
end Voronoi.Threes
