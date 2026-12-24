import Voronoi.Rings.Layers

/-!
# Testing all three roles by the diameter order
-/

namespace Voronoi.Rings

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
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
variable {κ₁ : Type} {tag : Finset S.label → κ₁} {h : ℕ}
variable {I₁ : Finset (Finset S.label)} {b : Option Bool}

open Horizon

def count (V : Motion χ) := V.need + 2
def price (V : Motion χ) (h : ℕ) := density (V.price (count V) h)

theorem moving (V : Motion χ) (u : I ⊆ S.M)
    (a : ∀ i ∈ I, Close f O i ∧ Distant S O i)
    (c : ∀ i ∈ I, ∀ j ∈ I, color S i = color S j) (b : Option Bool) :
    Recurs I (Model.diam (S:=S)) (f.R.pair b) (fun _ => ()) (count V)
      (price V (levels S.n)) := by
  intro E A mem edge _ ord
  rcases E.eq_empty_or_nonempty with z|l
  · exact Horizon.empty z _
  letI : Nonempty ↥E := Finset.nonempty_coe_sort.mpr l
  obtain ⟨lo,hi,p,h,g,w⟩ := layers (K:=10^7) (g:=fun t v => S.d (A t v))
    (fun t v => S.positive_d _ (u (mem t v)))
    (fun i j r x y => apart (u (mem i x)) (u (mem j y))
      (c _ (mem i x) _ (mem j y)) (ord i j r x y))
  apply Horizon.pay
  refine Copies.Price.sparse (V.cover (S:=S.inUnits O one_pos) (F:=edges E) (levels S.n)
    (a:=fun i => lo i/100) (z:=fun i => 101*hi i)
    (Nat.le_add_right ..) (fun i => (div_pos (p i) (by norm_num)).le) ?_ ?_ ?_) S.rank_size
  · intro i
    linarith only [p i,h i]
  · intro i j r
    linarith only [g r,p i,h i]
  intro x y m i
  let t : ↥E := ⟨(x,y),m⟩
  have v := f.roles.hit (u (mem i t)) b
  rw [edge i t] at v
  refine ⟨_,⟨v.mem,v.left,v.right,v.ne⟩,?_⟩
  intro z y₀
  have sz := v.mem_of y₀
  obtain ⟨d,r⟩ := a _ (mem i t)
  rw [Bundle.translated_foot,←dist_eq_norm]
  exact ⟨by linarith only [(w i t).1,r z sz],by
    linarith only [(w i t).2,upper (u (mem i t)) d sz]⟩

end
end Voronoi.Rings
