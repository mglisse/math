import Voronoi.TripleLists.Cut
import Voronoi.PowerBand.Reduce

/-!
# The four exceptional families
-/

namespace Voronoi.TripleLists

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths ShortPairs Needle Tier
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ}
variable {d n b h k : ℕ} {J K η δ H G c A ε : ℝ}
variable {p : Plot.Parameters (some d)}

theorem large (h : 0 < A) (v : Guard.Bound (χ:=χ) (Base c J A) (Rate .height 1)) :
    Guard.Bound (χ:=χ) (Flight.Framed Three c J) (Rate .height 1) := by
  apply cut (BroadRows.samples χ (by positivity : 0 < 1/A)) v
  rintro S ⟨d,a,t,U,g,b⟩
  refine ⟨fun i => A*a i ≤ 1,?_,fun I j l =>
    ⟨fun _ m => d _ (j m),a,t,U,g.sub j,⟨b.unit,fun _ m => b.near _ (j m)⟩,l⟩⟩
  intro I j l i m
  have y : 1/A ≤ a i := (div_le_iff₀' h).mpr (le_of_not_ge (l i m))
  obtain ⟨x,q,z,r,f⟩ := (g.band _ (j m)).1
  rw [one_mul] at f
  exact ⟨x,q,z,r,(mul_le_mul_of_nonneg_right y (S.positive_d _ (j m)).le).trans f⟩

theorem filter (p : 1 ≤ n) (w : 1 ≤ K) (b : Guard.Bound (χ:=χ) (Last n K c J A) (Rate .height 1)) :
    Guard.Bound (χ:=χ) (Base c J A) (Rate .height 1) := by
  let L (S : Sample R3 χ) := Base c J A S ∧ ∀ i ∈ S.M, Needle.Short n S i
  let T (S : Sample R3 χ) := L S ∧ ∀ i ∈ S.M, Close n S i
  have a : Guard.Bound (χ:=χ) T (Rate .height 1) := by
    apply cut (ShortRows.samples χ w) b
    intro S v
    refine ⟨fun i => ¬Soft.Large S K i,?_,?_⟩
    · intro I j z i m
      have t := v.1.1.1 i (j m)
      exact ⟨not_not.mp (z i m),fun q => (by omega : False).elim⟩
    intro I j z
    exact ⟨v.1.1.sub j,fun _ m => v.1.1.1 _ (j m),
      fun _ m => ⟨(v.1.2 _ (j m)).sub j m,(v.2 _ (j m)).sub j m,z _ m⟩⟩
  have d : Guard.Bound (χ:=χ) L (Rate .height 1) := by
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
end Voronoi.TripleLists
