import Voronoi.Iris.Path
import Voronoi.Inset.Lists

/-!
# Naming the angular cells on a row
-/

namespace Voronoi.Iris

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
{I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
variable {w w' : s.Cell → ℕ} {F n₁ n₂ D₁ D₂ : ℕ}
variable {B₀ : Stations.Data S.label} {π : ℕ → ℕ} {M₀ D₃ : ℕ}
variable {q₁ : Finset S.label → s.Cell} {d₁ : Finset S.label → ℝ}
variable {V : Motion χ}
open Plot.Model
local notation "D₀[" i "]" => Model.diam (S:=S) i
variable {E₀ : Finset (S.label × S.label)} {A₀ : Fin n → E₀ → Finset S.label}
variable {r₀ r₁ : Fin n} {a₀ a₁ : ↥E₀}
open Dial
open Batch Propagation
variable {b : Frame R3} {zone : Zone} {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ}
variable {h L₀ K₀ : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}
open Pointer
variable {q : Finset S.label → R3} {A₁ A₂ : g.Cell}
variable {x₀ y₀ z₀ : ↥I} {R₁ : ↥I → ↥I → Prop}
variable {β₁ γ₁ : Type} {row : Finset S.label → β₁} {tag : Finset S.label → γ₁}

def twice {α ι : Type} (r : ι → α) (i : ι) := (r i,r i)
abbrev Tag (g : Canopy.Net R3) := Finset (g.Cell × Bool)

/-- Names form chains of angular cells. On any such chain each name
occupies an interval. -/
structure Chains (f : Model S p) (I : Finset (Finset S.label)) (g : Canopy.Net R3)
    (row : Finset S.label → β₁) (tag : Finset S.label → γ₁) (n : ℕ) : Prop where
  paid : units I (twice row) tag ≤ 2*n
  below : ∀ i ∈ I, ∃ U : g.Cell, ∀ j ∈ I, row i = row j → tag i = tag j → cube g f j ≤ U
  between : ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → ∀ ⦃k⦄, k ∈ I →
    row i = row j → row i = row k → tag i = tag k →
    cube g f i ≤ cube g f j → cube g f j ≤ cube g f k → tag i = tag j

theorem Chains.join (a : Chains f I g row tag n) (mi : i ∈ I) (mj : j ∈ I)
    (r : row i = row j) (t : tag i = tag j) :
    ∃ U : g.Cell, cube g f i ≤ U ∧ cube g f j ≤ U := by
  obtain ⟨U,h⟩ := a.below _ mi
  exact ⟨U,h _ mi rfl rfl,h _ mj r t⟩

theorem account {α β γ δ ι : Type} {L : Finset ι}
    {e : ι → α × α} {l : ι → β × β} {u : ι → γ} {v : ι → δ}
    (h : Knows L (fun i => (l i,v i)) (fun i => (e i,u i))) :
    units L e u ≤ units L l v := h.card

theorem Chains.bill {α ι : Type} {z : Finset S.label → α × α} {y : Finset S.label → ι}
    (a : Chains f I g (fun i => (z i,y i)) tag n) :
    units I z (fun i => (y i,tag i)) ≤ 2*n := by
  refine le_trans (account ?_) a.paid
  intro i _ j _ h
  obtain ⟨t,v⟩ := Prod.mk.inj h
  obtain ⟨u,w⟩ := Prod.mk.inj (Prod.mk.inj t).1
  exact Prod.ext u (Prod.ext w v)

theorem references (c : Grid f I q g m) (a : Condense.Prepared f I row n) :
    ∃ r : Finset S.label → g.Cell, units I (twice row) r ≤ n ∧
      ∀ i ∈ I, cube g f i ≤ r i := by
  obtain ⟨J,j,v,h⟩ := a
  choose! k mk pair _ d using h
  refine ⟨fun i => leaf g f (k i),?_,fun i u => c.pad u (c.cells.mem _ (j (mk i u))) (d i u)⟩
  let t i := (twice row i,leaf g f i)
  apply le_trans _ (card_image_le (f:=t) (s:=J) |>.trans v)
  apply card_le_card
  intro y u
  obtain ⟨i,mi,rfl⟩ := mem_image.mp u
  exact mem_image.mpr ⟨k i,mk _ mi,Prod.ext (Prod.ext (pair i mi) (pair i mi)) rfl⟩

end
end Voronoi.Iris
