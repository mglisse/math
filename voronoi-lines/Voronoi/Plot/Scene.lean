import Voronoi.Plot.Signs

/-!
# Common spatial data for all subsequent tests
-/

namespace Voronoi.Plot

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V : R3} {d r s c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
variable {p : Parameters χ} {o : ℤ}
variable {f : Model S p} {b : Frame R3} {g : Canopy.Net R3}

open Model

structure Scene (f : Model S p) where
  signed : Signed f
  offset : ℤ
  chart : Ticks.Chart S.M f.q (diam (S:=S)) offset
  net : Canopy.Net R3
  ref : S.label × S.label → R3
  close : ∀ i ∈ S.M, f.H i ≤ f.t i → 10^39*dist (ref (f.R.short i)) (f.pos i) ≤ S.d i
  cells : Canopy.Ready S.M net f.pos (ref ∘ f.R.short) f.last (lower (S:=S))
    (f.coarse offset) f.wide (10^24)

def Scene.sub (u : Scene f) (j : I ⊆ S.M) : Scene (f.sub j) :=
  ⟨u.signed.sub j,u.offset,u.chart.sub j,u.net,u.ref,fun _ m => u.close _ (j m),u.cells.sub j⟩

def cost (B D : ℕ) := (Canopy.cost B D * Fintype.card Ticks.Color) * Fintype.card Choice

theorem scene (a : Spatial.Packing R3 8 b₀) (b : Spatial.Packing (R3 × ℝ) (10^24) n₀)
    (f : Model S p) :
    Sight.Select S.M (cost b₀ n₀) (fun I => ∃ j : I ⊆ S.M, Nonempty (Scene (f.sub j))) := by
  obtain ⟨r,h⟩ := f.reference
  apply (signs f).next
  rintro I j _ ⟨_,⟨u⟩⟩
  apply (Ticks.paint (diam (S:=S)) (Q:=f.q) (I:=I) (fun _ m => f.enough (j m))).next
  rintro J v _ ⟨o,w⟩
  apply (Canopy.ready a b f.pos (r ∘ f.R.short) (I:=J) (fun _ m => f.span (j (v m)) o)).map
  rintro L l _ ⟨g,z⟩
  have y := l.trans v
  have t := y.trans j
  refine ⟨t,⟨?_,o,w.sub l,g,r,fun _ m => h _ (t m),z⟩⟩
  exact u.sub y

theorem available :
    ∃ B, ∀ {S : Sample R3 χ} {p : Parameters χ} (f : Model S p),
      Sight.Select S.M B (fun I => ∃ j : I ⊆ S.M, Nonempty (Scene (f.sub j))) := by
  obtain ⟨b,a⟩ := Spatial.packing R3 8
  obtain ⟨d,u⟩ := Spatial.packing (R3 × ℝ) (10^24)
  exact ⟨cost b d,scene a u⟩

end
end Voronoi.Plot
