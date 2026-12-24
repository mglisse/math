import Voronoi.Hinge.Chart

/-!
# The weighted scalar selection costs only a constant factor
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
variable {d' : Annuli m space}

def steps (m : ℕ) := 2*Spacing.steps space m+2
def cost (B₀ M : ℕ) := M*(2*(B₀*2))

def Reserve (t : Fin m → Fin h) := ∃ u v, u < v ∧ ∀ i, t i < u

theorem choose [Fintype ι] (g₀ : Tripod.Tools p)
    (pack : Spatial.Packing R3 (1+1) B₀) (d : Clock s I zone b ε K₀ n)
    (r' : Trial (rows s I zone b q) o₀ E₀ M names L₁ ref r₀)
    (gaps : Gaps s I zone b q o₀) (l : steps m ≤ h)
    (go : ∀ F ⊆ E₀, F.Nonempty → ∀ t : Fin m → Fin h, Reserve t →
      ∀ c, Chart f zone b F L₁ (r₀ ∘ t) c → Cheap F l₀) :
    Cheap E₀ (cost B₀ l₀) := by
  rcases E₀.eq_empty_or_nonempty with z|z
  · subst E₀
    intro w
    simp
  let y := schedule (Spacing.steps space m) h l
  obtain ⟨u,t,a,x,q₀⟩ := band d (rack r' d.mem gaps y) z positive le_rfl
  refine q₀.group d pack ?_
  intro F sub A p C z v
  have t₀ : Anchor f zone b F L₁ (r₀ ∘ y.use) u t a x A C := ⟨q₀.sub sub,p,z,v⟩
  exact go F sub ⟨A,p⟩ (y.use ∘ t) ⟨y.cut,y.last,y.next,fun i => y.before _⟩ C (t₀.chart d g₀)

end
end Voronoi.Hinge
