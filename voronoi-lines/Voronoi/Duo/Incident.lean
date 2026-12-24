import Voronoi.Duo.Station

/-!
# An intermediate visit aligns comparisons at both ends
-/

namespace Voronoi.Duo

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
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

theorem Advance.last (h : Advance s T j k) (mk : k ∈ S.M) (e : Bool) :
    1000*T ≤ S.r k * delta f e j k := by
  refine (h.clear e).trans ?_
  rw [mul_assoc]
  exact mul_le_of_le_one_left (mul_nonneg (S.positive_r _ mk).le (Dial.nonneg ..)) p.units.toSetup.cap

/-- At the shared end, use the whole turn from the intermediate
visit to the last. This pays for changing roles at the last visit
even if its radius has decreased. -/
theorem incident (u : Located f O T i) (v : Located f O T j) (w : Located f O T k)
    (a : f.R.atEnd e i = f.R.atEnd e j) (b : Gap f T i j) (h : Advance s T j k) :
    Stations.Move S (axis s e) (f.t i) i (f.R.x i) k (f.R.x k) := by
  have t : Stations.Turn S j k (f.R.atEnd e i) (axis s e) (f.t j) := by
    rw [a]
    exact h.turn e
  obtain ⟨g,l⟩ := Interior.join (u.watch v a).reading (signs s u.mem e) t
    (f.pt u.mem) (b.discount u.mem)
  have last : 1000*T ≤ S.r k*‖normal S j (f.R.atEnd e i)-normal S k (f.R.atEnd e i)‖ := by
    have z := h.last w.mem e
    unfold delta pole at z
    rw [←common h.pair e] at z
    rw [a]
    exact z
  let d := Stations.value S (axis s e) i (f.R.atEnd e i) -
    Stations.value S (axis s e) k (f.R.atEnd e i)
  have early : f.t i/100 ≤ S.r i*d := by
    unfold d Dial.axis
    linarith only [g.first]
  have late : 200*T ≤ S.r k*d := by
    unfold d Dial.axis
    linarith only [last,u.pos,mul_le_mul_of_nonneg_left l (S.positive_r _ w.mem).le]
  have q : 100*‖S.Q i (f.R.atEnd e i)-S.Q i (f.R.x i)‖ ≤ f.t i/100 := by
    change 100*‖point f e i-f.pos i‖ ≤ _
    linarith only [u.tiny e]
  have r : 100*‖S.Q k (f.R.atEnd e i)-S.Q k (f.R.x k)‖ ≤ 200*T := by
    rw [a,common h.pair e]
    change 100*‖point f e k-f.pos k‖ ≤ _
    linarith only [w.chord e]
  have m := Interior.change u.mem w.mem g.turn early late q r
  exact ⟨m.turn,by unfold Dial.axis; linarith only [m.first]⟩

end
end Voronoi.Duo
