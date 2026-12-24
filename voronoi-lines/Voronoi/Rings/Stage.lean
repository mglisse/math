import Voronoi.Rings.Moving

/-!
# The case with no contact near the origin
-/

namespace Voronoi.Rings

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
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

def Paid (V : Motion χ) (h n : ℕ) :=
  Depot.Allowed h n (count V) (price V h)

theorem paid (V : Motion χ) (pv : ∀ b, Agreement.Bound depth₀ (V.price b)) :
    Needle.Uniform (Paid V) (Agreement.Bound depth₀) := by
  have v := Once.expense (count V) (OneBand.density (pv (count V)))
  exact ⟨_,v,fun _ _ h => Depot.allowed (Nat.le_add_left _ _) h⟩

theorem travel (f : Model S p) (mi : i ∈ S.M) :
    S.d i ≤ 2 * Ticks.pow16 (D₀[i]+1) ∧ Ticks.pow16 (D₀[i]+1) ≤ f.t i := by
  have u : S.d i < Ticks.pow16 (D₀[i]+1) := Ticks.upper _
  refine ⟨by linarith only [u,S.positive_d _ mi],Ticks.above (f.pt mi) ?_⟩
  have v := f.enough mi
  have w := (f.raised mi).1
  unfold Model.diam
  omega

theorem stage (q : Paid V h n) (eq : levels S.n = h) (z : Needle.Prices S f.t f.R n)
    (u : I ⊆ S.M) (a : ∀ i ∈ I, Close f O i ∧ Distant S O i) :
    Sight.Select I 16 (Sight.Stage f.R h n) := by
  apply Sight.select ((card_le_univ (I.image (color S))).trans (by simp))
  intro J j _ c
  subst h
  exact ⟨ℤ,inferInstance,Model.diam (S:=S),_,_,q,
    moving V (j.trans u) (fun _ m => a _ (j m)) c,
    (z.localAt _ (fun d => Ticks.pow16 (d+1)) (fun _ => travel f)).sub (j.trans u)⟩

end
end Voronoi.Rings
