import Voronoi.Hinge.Rows

/-!
# The retained indices and two spare observations for each suffix
-/

namespace Voronoi.Hinge

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {θ τ ε δ σ A B C D T K R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
open Dial Batch Pointer Scalar
variable {b c : Frame R3} {zone : Zone} {h L₀ K₀ : ℕ}
variable {β₁ : Type} {q : Finset S.label → β₁} {a₁ : Tape.Plan s I β₁} {x₀ y₀ z₀ : I}
variable {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ} {hard : Prop}

variable {ι : Type} {M : ℕ} {E₀ : Finset (ι × ι)} {L₁ : ι → S.label} {name : ι × ι → β₁}
variable {ref : ι → I} {r₀ : Fin h → ι × ι → I} {V₀ : Finset (ι × ι)} {u v : Fin h}
variable {a₀ c₀ : ι × ι} {o₀ : Suffix.Role}
variable {w : Fin h} {l₁ l₂ : Fin h → ℝ}
open Rail Timeline
variable {names : ι × ι → Tape.Row s β₁ Unit}
variable {t : Fin m → Fin h} {y₁ : ℝ} {a : Annuli m K}
variable {u₁ v₁ : Fin h} {H₀ B₀ : ℕ} {S₀ : Finset S.label → ℝ}
open Departure

structure Schedule (m h : ℕ) where
  use : Fin m ↪o Fin h
  cut : Fin h
  last : Fin h
  before : ∀ i, use i < cut
  gap : ∀ ⦃i j⦄, i < j → ∃ w, use i < w ∧ w < use j
  next : cut < last

def schedule (m h : ℕ) (g : 2*m+2 ≤ h) : Schedule m h where
  use := OrderEmbedding.ofStrictMono (fun i => (⟨2*i.val,by omega⟩ : Fin h)) (by
    intro i j l; simp only [Fin.lt_def] at *; omega)
  cut := ⟨2*m,by omega⟩
  last := ⟨2*m+1,by omega⟩
  before := by intro i; change 2*i.val < 2*m; omega
  gap := by
    intro i j l
    exact ⟨⟨2*i.val+1,by omega⟩,show 2*i.val < 2*i.val+1 by omega,
      show 2*i.val+1 < 2*j.val by omega⟩
  next := by simp [Fin.lt_def]

theorem rack (r' : Trial (rows s I zone b q) o₀ E₀ M names L₁ ref r₀)
    (sub : I ⊆ S.M) (g₀ : Gaps s I zone b q o₀) (w : Schedule m h) :
    Rack f zone b E₀ L₁ (r₀ ∘ w.use) := by
  refine ⟨fun _ _ h => (labels r' sub h _).1,fun _ _ h => (labels r' sub h _).2,?_⟩
  intro i j l A p C q
  obtain ⟨v,u,y⟩ := w.gap l
  exact Hinge.ahead (u:=w.use i) (v:=w.use j) r' g₀ u y p q

theorem flight (q₀ : Rack f zone b E₀ L₁ r₀) (a : StrictMono t ∨ StrictAnti t) :
    Kite.Flight f zone b E₀ (r₀ ∘ t) := by
  intro i j k l r A p C q
  exact a.imp (fun g => q₀.ahead (g l) _ q _ p) (fun g => q₀.ahead (g r) _ q _ p)

end
end Voronoi.Hinge
