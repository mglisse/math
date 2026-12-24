import Voronoi.Merger.Test

/-!
# The two angular selection estimates
-/

namespace Voronoi.Merger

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
open Iris
variable {rep : Finset S.label → Finset S.label}
variable {a : Bool → Finset S.label → Tag g} {r : Finset S.label → β₁}
open Pupil
variable {U₀ : Finset S.label → g.Cell}
variable {key : Finset S.label → Inset.Key s} {t : Finset S.label → Tag g}
variable {b₁ C₁ : ℕ}

def expense (b r h C n m : ℕ) :=
  (1 + Tape.price b r h C n * Iris.cost m) * Tape.price b r h C n * Iris.cost m

theorem count (v : Pupil.LongTest p m h b₁ C₁) (w : ShortTest p m h b₁ C₁)
    (x : Ready p m u) (eq : levels S.n = h) (c : Listed s I .stable K₀ n)
    (y : Setting f I .stable b ε) (r : ℕ) :
    I.card ≤ 2*(K₀*u h) * expense b₁ r h C₁ n m := by
  obtain ⟨J,t,d,rep,z⟩ := Pupil.choose c.toData
  refine Tape.pair (s:=s) (b₁:=b₁) (C₁:=C₁) (B:=Iris.cost m) (N:=Iris.cost m)
    c.mem eq c.band t ?_ ?_ r
  · apply (x (c.sub t) (pole f false)).map
    rintro L j _ ⟨g,key,k,a,l,q⟩
    rw [eq] at q
    exact first v w eq (c.toData.sub (j.trans t)) (y.sub (j.trans t)) (d.sub j) l q
  apply (x c (pole f false ∘ rep)).map
  rintro L j _ ⟨g,key,k,a,l,q⟩
  rw [eq] at q
  exact Pupil.second v eq (c.toData.sub j) (y.sub j) (z.sub j) l q.long

theorem stable (v : Pupil.LongTest p m h b₁ C₁) (w : ShortTest p m h b₁ C₁)
    (x : Ready p m u) (n r : ℕ) :
    Goal p .stable h n (2 * u h * expense b₁ r h C₁ n m * 4) := by
  intro S f s eq I K₀ c
  rw [←mul_assoc]
  apply (Pointer.aim s c.toData).pay
  rintro J j _ ⟨b,ε,y⟩
  exact (count v w x eq (c.sub j) y r).trans_eq (by ring)

end
end Voronoi.Merger
