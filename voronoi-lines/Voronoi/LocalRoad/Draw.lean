import Voronoi.LocalRoad.Tally

/-!
# A normal key on each color class
-/

namespace Voronoi.LocalRoad

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Travel Synchrony Tier
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {N O Z X Y U : R3} {c δ ε η J L R K T D : ℝ}
variable {b n m q k h : ℕ} {P : Angles χ} {f f₀ g₀ x y : ℕ → ℕ} {V : ℕ → Motion χ}
variable {p : Polar.Test R3 q χ} {g : Finset S.label → Finset S.label}
variable {z₀ : Finset S.label → R3} {b₁ N₀ : ℕ}

open Road

theorem draw (P : Angles χ) (d : TravelTest.Checks χ f₀ g₀)
    (grid : Spatial.Packing R3 4000 b)
    (h : Patch (P.atQ (levels S.n)) S T D U) (t₀ : Travel.Thin S T) :
    Tandem.Draw R3 (rows P (f₀ (levels S.n))) (gap P)
      (cost P (f₀ (levels S.n)) (levels S.n) (g₀ (levels S.n))) (b*2+1) S := by
  let n := f₀ (levels S.n)
  let p := P.atQ 0
  have sm : 40000 ≤ gap P := le_max_left _ _
  have lg : 32*p.K ≤ gap P := (le_max_left _ _).trans (le_max_right _ _)
  have w : 10000000000000000000*Width.cut p ≤ gap P :=
    (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨z,e⟩ := heads S
  obtain ⟨g,c,l,a⟩ := (space e h.pos).group grid
  refine ⟨c,l,?_⟩
  intro I sub ne col
  obtain ⟨i,m⟩ := ne
  let Y := S.piece c i
  have s : Y.M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have r : I ⊆ Y.M := fun _ u => mem_fiber.mpr ⟨sub u,col _ u _ m⟩
  have v : Scene (P.atQ (levels Y.n)) Y T D U z g :=
    ⟨⟨h.toRange.sub s,fun _ m => h.box _ (s m)⟩,e.sub s,a.restrict i⟩
  have t : Overlay.Test Y.M (key Y D z g) (rows P n) (gap P)
      (cost P n (levels S.n) (g₀ (levels S.n))) :=
    Overlay.test Y.rank_size fun _ j A =>
      tally v (t₀.sub s) j A lg w sm (P.bound _ Y) d (Nat.lt_succ_self _)
  exact ⟨_,t.sub r,fun _ l _ p => v.band (r l) (r p)⟩

end
end Voronoi.LocalRoad
