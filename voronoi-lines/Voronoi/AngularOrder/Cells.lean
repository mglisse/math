import Voronoi.AngularTest.Short

/-!
# An angular order on proposed representatives
-/

namespace Voronoi.AngularOrder

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Breadth Paths ShortPairs Tickets SpatialTree Voronoi.Plot Plot.Model Dial Rings
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L H : ℝ}
variable {n m h q F : ℕ} {P : Angles χ}
variable {I I₁ : Finset (Finset S.label)} {p : Plot.Parameters χ} {f : Model S p}
variable {e e' big : Bool} {b : Option Bool} {κ₁ : Type} {tag : Finset S.label → κ₁}
variable {E₀ : Finset (S.label × S.label)} {A₀ : Fin n → E₀ → Finset S.label}
variable {r₀ r₁ : Fin n} {a₀ a₁ : ↥E₀}
variable {G : Departure.Gauge}
open AngularTest
variable {u : Test p} {v : Finset S.label → R3} {g : Canopy.Net R3}
variable {w : g.Cell → ℕ} {D₁ D₂ : ℕ}

def level (f : Model S p) (big : Bool) (i : Finset S.label) :=
  Ticks.tick (error f big i)

def cell (g : Canopy.Net R3) (f : Model S p) (big : Bool) (v : Finset S.label → R3)
    (i : Finset S.label) := g.cell (v i) (level f big i)

def shade (u : Test p) := 10^14*u.A

/-- The order uses v. The origin of the annuli later used for
the graph test will be a true normal of a core observation. -/
structure Cells (u : Test p) (f : Model S p) (big : Bool) (I : Finset (Finset S.label))
    (O : R3) (v : Finset S.label → R3) (g : Canopy.Net R3) : Prop
    extends Partner.Facts f I O big where
  accurate : ∀ i ∈ I, dist (v i) (normalAt f i) ≤ 2*radius u f big i
  member : ∀ i ∈ I, v i ∈ g.S
  inside : ∀ i ∈ I, g.Within (level f big i)
  color : Canopy.Apart I g v (level f big) (shade u)
  sparse : Canopy.Sparse I (level f big)

theorem choose (a : Spatial.Packing R3 8 D₁)
    (c : Spatial.Packing (R3 × ℝ) (shade u) D₂)
    (z : Partner.Facts f I O big)
    (h : ∀ i ∈ I, dist (v i) (normalAt f i) ≤ 2*radius u f big i) :
    Sight.Select I (Canopy.cost D₁ D₂)
      (fun J => ∃ g, Cells u f big J O v g) := by
  apply (Canopy.ready a c v v (I:=I) (lo:=level f big) (v:=level f big)
    (w:=level f big) (hi:=level f big) (fun _ _ => ⟨le_rfl,le_rfl,le_rfl⟩)).map
  rintro J j _ ⟨g,b⟩
  exact ⟨g,z.sub j,fun _ m => h _ (j m),b.mem,fun _ m => b.span _ m _ le_rfl le_rfl,
    b.fine,b.sparse⟩

namespace Cells
variable (c₀ : Cells u f big I O v g)
include c₀

theorem sub (j : I₁ ⊆ I) : Cells u f big I₁ O v g :=
  ⟨c₀.toFacts.sub j,fun _ m => c₀.accurate _ (j m),fun _ m => c₀.member _ (j m),
    fun _ m => c₀.inside _ (j m),c₀.color.sub j,c₀.sparse.sub j⟩

theorem scale (mi : i ∈ I) : (cell g f big v i).radius = Ticks.pow16 (level f big i) :=
  g.level (c₀.inside _ mi) _

theorem bounds (mi : i ∈ I) :
    (cell g f big v i).radius ≤ error f big i ∧
      error f big i ≤ 16*(cell g f big v i).radius := by
  have t := Ticks.upper (error f big i)
  rw [Ticks.succ] at t
  rw [c₀.scale mi]
  exact ⟨Ticks.lower (actual f big (c₀.mem mi)),t.le⟩

theorem near (mi : i ∈ I) :
    dist (cell g f big v i).center (v i) ≤ 2*(cell g f big v i).radius :=
  g.above (g.contains ..) (c₀.member _ mi)

theorem comparable (mi : i ∈ I) (mj : j ∈ I)
    (a : cell g f big v i ≤ cell g f big v j) :
    dist (v i) (v j) ≤ 4*(cell g f big v i).radius :=
  g.inside (g.contains ..) (c₀.member _ mi) (a.trans (g.contains ..)) (c₀.member _ mj)

end Cells

end
end Voronoi.AngularOrder
