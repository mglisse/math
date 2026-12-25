import Voronoi.HingeRows.Anchor

/-!
# Each edge selects rounds for every patch through it
-/

namespace Voronoi.HingeRows

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder Hinge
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
variable {d' : Annuli m space}

def budget (m : ℕ) := 2*Spacing.steps spacing m+2
def steps (m : ℕ) := 3*(2*budget m)
def cost (m B : ℕ) := B*(2*(budget m)^m)

def Valid (s : Scene f) (zone : Zone) (b : Frame R3) (q : Finset S.label → β₁)
    (o₀ : Suffix.Role) (E₀ : Finset (ι × ι)) (M : ℕ) (names : ι × ι → Tape.Row s β₁ Unit)
    (L₁ : ι → S.label) (ref : ι → I) (r₀ : Fin h → ι × ι → I) (t : Fin m → Fin h) :=
  Trial (rows s I zone b q) o₀ E₀ M names L₁ ref r₀ ∧ Reserve t ∧
    ∃ c, Chart f zone b E₀ L₁ (r₀ ∘ t) c

theorem bands (g₀ : Tripod.Tools p) (d : Clock s I zone b ε K₀ n)
    (a : Trial (rows s I zone b q) o₀ (around E₀ a₀) M names L₁ ref r₀)
    (r : Gaps s I zone b q o₀) (k : a₀ ∈ E₀) (l : budget m ≤ h) :
    ∃ t : Fin m → Fin h, ∀ V ⊆ E₀, LocalForks.Patch V → a₀ ∈ V →
      Valid s zone b q o₀ V M names L₁ ref r₀ t := by
  let y := schedule (Spacing.steps spacing m) h l
  obtain ⟨u,t,ann,x,q₀⟩ := band d (rack a d.mem r y) (present k) positive le_rfl
  refine ⟨y.use ∘ t,?_⟩
  intro V sub p m
  have t₀ := inside p sub m
  exact ⟨Rail.sub a (OrderIso.refl _).toOrderEmbedding t₀,
    ⟨y.cut,y.last,y.next,fun i => y.before _⟩,chart (r₀:=r₀ ∘ y.use) (t:=t) g₀ d q₀ t₀ p⟩

end
end Voronoi.HingeRows
