import Voronoi.Duo.Incident

/-!
# Comparisons of incident edges after taking alternate rows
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

theorem match_role (f : Model S p) (mi : i ∈ S.M) (mk : k ∈ S.M)
    (a : x = f.R.x i ∨ x = f.R.y i) (b : x = f.R.x k ∨ x = f.R.y k) :
    ∃ e, f.R.atEnd e i = f.R.atEnd e k := by
  have v : S.color (f.R.x i) = S.color (f.R.x k) := congrArg Prod.fst (f.data.same _ mi _ mk)
  rcases a with a|a <;> rcases b with b|b
  · exact ⟨false,a.symm.trans b⟩
  · rw [←a,b] at v
    exact ((f.chord mk).hit.ne_color v.symm).elim
  · rw [←b,a] at v
    exact ((f.chord mi).hit.ne_color v).elim
  exact ⟨true,a.symm.trans b⟩

structure Rows (s : Scene f) (O : R3) (T : ℝ) (A₀ : Fin n → E₀ → Finset S.label) : Prop where
  loc : ∀ i a, Located f O T (A₀ i a)
  edge : ∀ i a, f.R.short (A₀ i a) = a.val
  gap : ∀ ⦃i j⦄, i < j → ∀ a b, Gap f T (A₀ i a) (A₀ j b)
  rise : ∀ ⦃i j⦄, i < j → ∀ a, Advance s T (A₀ i a) (A₀ j a)

namespace Rows
open Strides (step between)
variable {A₁ : Fin (2*n) → E₀ → Finset S.label}
variable (b : Rows s O T A₁)
include b

theorem move (l : r₀ < r₁) (a : f.R.atEnd e (A₁ (step r₀) a₀) =
    f.R.atEnd e (A₁ (step r₁) a₁)) :
    Stations.Move S (axis s e) (f.t (A₁ (step r₀) a₀)) (A₁ (step r₀) a₀)
      (f.R.x (A₁ (step r₀) a₀)) (A₁ (step r₁) a₁) (f.R.x (A₁ (step r₁) a₁)) := by
  obtain ⟨g,h⟩ := between l
  have v := b.rise h a₁
  exact incident (b.loc _ _) (b.loc _ _) (b.loc _ _) (a.trans (common v.pair e).symm)
    (b.gap g _ _) v

theorem agree (l : r₀ < r₁) (a : ↥E₀) (e : Bool) : axis s false = axis s e := by
  have z := (b.rise ((between l).1.trans (between l).2) a).pair
  have w := (b.loc (step r₀) a).mem
  have d := Stations.Move.agree (b.move l (common z false)) (b.move l (common z e)) w (f.pt w)
  unfold Dial.axis
  rw [d]

theorem compare (l : r₀ < r₁) (h : x = a₀.val.1 ∨ x = a₀.val.2)
    (k : x = a₁.val.1 ∨ x = a₁.val.2) :
    Stations.OrderAt S (axis s false) p.c f.t (A₁ (step r₀) a₀) (f.R.x (A₁ (step r₀) a₀))
      (A₁ (step r₁) a₁) (f.R.x (A₁ (step r₁) a₁)) := by
  rw [← b.edge (step r₀) a₀] at h
  rw [← b.edge (step r₁) a₁] at k
  have w := (b.loc (step r₀) a₀).mem
  obtain ⟨e,a⟩ := match_role f w (b.loc (step r₁) a₁).mem h k
  rw [b.agree l a₀ e]
  exact (b.move l a).ordered w (f.pt w) p.units.tiny p.units.pos le_rfl

end Rows

end
end Voronoi.Duo
