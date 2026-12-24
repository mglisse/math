import Voronoi.Kite.Angular

/-!
# Projecting arbitrary selections back to the original trial
-/

namespace Voronoi.Kite

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d θ τ ε δ σ A B C D T K R ρ κ η J L : ℝ}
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

def pick {A B C : Type} (r : Fin h → A → B) (t : C → A → Fin h) : C → A → B :=
  fun i a => r (t i a) a

def Named (s : Scene f) (E₀ : Finset (ι × ι)) (L₁ : ι → S.label)
    (name : ι × ι → β₁) (r₀ : Fin h → ι × ι → I) :=
  ∀ u v, ∀ a ∈ E₀, ∀ c ∈ E₀, L₁ a.1 = L₁ c.1 → L₁ a.2 = L₁ c.2 →
    s.coarse (r₀ u a).val = s.coarse (r₀ v c).val → name a = name c

theorem picked (t : Trial a₁ (some e) E₀ M name L₁ ref r₀) (m₀ : I ⊆ S.M)
    (r : Named s E₀ L₁ name r₀) (k : Fin m → ι × ι → Fin h) :
    Table s I e E₀ L₁ name M (pick r₀ k) :=
  ⟨m₀,fun _ _ z => Rail.near t z _,fun _ _ z => Rail.far t z _,
    fun _ _ _ a _ c w => Rail.cell t a c w _ _,
    fun _ _ _ a _ c => r _ _ _ a _ c,t.copies⟩

theorem named {name : ι × ι → Tape.Row s β₁ Unit}
    (t : Trial (rows s I zone b q) (some e) E₀ M name L₁ ref r₀) :
    Named s E₀ L₁ name r₀ := by
  intro u v a p c r i j k
  rw [←Rail.row t p u,←Rail.row t r v]
  exact Scalar.long.mpr ⟨(Rail.pair t p u).trans ((Prod.ext i j).trans (Rail.pair t r v).symm),k⟩

end
end Voronoi.Kite
