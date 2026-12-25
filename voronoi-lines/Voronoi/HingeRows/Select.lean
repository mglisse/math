import Voronoi.HingeRows.Bands

/-!
# Grouping by indices only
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

theorem select (g₀ : Tripod.Tools p) (d : Clock s I zone b ε K₀ n) (r : Gaps s I zone b q o₀)
    (l : steps m ≤ h) (g : cost m B₀ ≤ H₀)
    (test : ∀ ⦃ι : Type⦄ [Fintype ι] (E : Finset (ι × ι)) (names : ι × ι → Tape.Row s β₁ Unit)
      (L : ι → S.label) (ref : ι → I) (x : Fin (budget m) → ι × ι → I)
      (t : Fin m → Fin (budget m)),
      (∀ V ⊆ E, LocalForks.Patch V → Valid s zone b q o₀ V Joint.copies names L ref x t) →
      Cheap E B₀) :
    TapeRows.Test (rows s I zone b q) o₀ h H₀ := by
  intro ι _ E names L ref x a
  let r₀ := x ∘ rounds (n:=budget m) l
  have y (A) (w : A ∈ E) := bands g₀ d (r₀:=r₀) (trial a l A) r w (m:=m) le_rfl
  haveI : Nonempty (Fin (budget m)) := ⟨⟨0,by unfold budget; omega⟩⟩
  choose! t z using y
  have b : Cheap E (cost m B₀) := by
    refine ContactOrder.finite_code t (by simp) ?_
    rintro V u ⟨A,p⟩ same
    refine test V names L ref r₀ (t A) ?_
    intro F v q
    obtain ⟨B,h⟩ := q.some
    rw [same _ p _ (v h)]
    exact z B (u (v h)) F (v.trans u) q h
  exact fun v => (b v).trans (Nat.mul_le_mul_right _ g)

end
end Voronoi.HingeRows
