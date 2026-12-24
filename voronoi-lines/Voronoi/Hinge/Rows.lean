import Voronoi.Hinge.Base

/-!
# From either scalar row test to the same observation schedule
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

def Gaps (s : Scene f) (I : Finset (Finset S.label)) (zone : Zone) (b : Frame R3)
    (q : Finset S.label → β₁) (o₀ : Suffix.Role) :=
  ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I →
    (rows s I zone b q).name o₀ i = (rows s I zone b q).name o₀ j →
    stamp f zone b i < stamp f zone b j → Ahead f zone b i j

theorem gaps (d : Clock s I zone b ε K₀ n) (q : Finset S.label → β₁) (e : Bool) :
    Gaps s I zone b q (some e) := by
  intro i mi j mj a l
  obtain ⟨v,u⟩ := Scalar.long.mp a
  unfold Ahead
  have x := le_max_left (Pointer.width f zone i) (Pointer.width f zone j)
  linarith only [d.gap mi mj v u l,x,width_pos f (d.mem mi) zone]

theorem short {q₂ : Finset S.label → ℕ} (d : Slabs.Rows s I b ε K₀ n m H₀ q₂ S₀) :
    Gaps s I .middle b q₂ none := by
  intro i mi j mj a l
  obtain ⟨v,_⟩ := Scalar.short.mp a
  unfold Ahead
  have x := le_max_left (Pointer.width f .middle i) (Pointer.width f .middle j)
  linarith only [(d.gaps mi mj v l).1,x,width_pos f (d.mem mi) .middle]

variable (r' : Trial (rows s I zone b q) o₀ E₀ M names L₁ ref r₀)
include r'

theorem labels (sub : I ⊆ S.M) (p₁ : a₀ ∈ E₀) (i : Fin h) :
    L₁ a₀.1 ∈ (r₀ i a₀).val ∧ L₁ a₀.2 ∈ (r₀ i a₀).val := by
  have y := Rail.pair r' p₁ i
  have m := sub (r₀ i a₀).property
  rw [←show (f.R.pair o₀ (r₀ i a₀).val).1 = L₁ a₀.1 from congrArg Prod.fst y,
    ←show (f.R.pair o₀ (r₀ i a₀).val).2 = L₁ a₀.2 from congrArg Prod.snd y]
  cases o₀ with
  | none => exact ⟨(f.chord m).hit.left,(f.chord m).hit.right⟩
  | some e => exact ⟨(f.roles.long m e).left,(f.roles.long m e).right⟩

theorem strict (l : u < v) (p₁ : a₀ ∈ E₀) (p₂ : c₀ ∈ E₀) :
    stamp f zone b (r₀ u a₀).val < stamp f zone b (r₀ v c₀).val :=
  (Tape.rank_lt (time:=stamp f zone b) (r₀ u a₀).property (r₀ v c₀).property).mp
    (r'.later _ _ l _ p₁ _ p₂)

theorem ahead (g₀ : Gaps s I zone b q o₀) (l : u < w) (l' : w < v)
    (p₁ : a₀ ∈ E₀) (p₂ : c₀ ∈ E₀) :
    Ahead f zone b (r₀ u a₀).val (r₀ v c₀).val :=
  le_trans (g₀ (r₀ u a₀).property (r₀ w a₀).property
    ((Rail.row r' p₁ u).trans (Rail.row r' p₁ w).symm) (strict r' l p₁ p₁))
    (strict r' l' p₁ p₂).le

end
end Voronoi.Hinge
