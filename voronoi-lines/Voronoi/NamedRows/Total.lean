import Voronoi.NamedRows.Boxes
import Voronoi.EqualBoxes.Loans

/-!
# The single exponential reduction for diameter positions
-/

namespace Voronoi.NamedRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps RadialKeys Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {γ : Type} {name : S.label → S.label → γ} {w : Finset S.label → ℝ}
variable {p : Finset S.label → R3 × ℝ} {D₀ : DiameterRows.Scheme d} {J' : ℕ}
variable {x₀ y₀ : ℕ → ℕ}

theorem total (D₀ : DiameterRows.Scheme d) (pg : 1 ≤ G) (L : ℕ)
    (u : Rate .height 0 x₀) (v : Rate .height 1 y₀) :
    ∃ (K : ℝ) (x y : ℕ → ℕ), 1 ≤ K ∧ Rate .height 0 x ∧ Rate .height 1 y ∧
      ∀ {S : Sample R3 (some d)} {γ : Type} {name : S.label → S.label → γ} {h : ℕ},
        EqualBoxes.Tall D₀ S → 0 < x₀ h → Bound S name S.d G h L (x₀ h) (y₀ h) →
        NamedKeys.Places name S.M (Guard.band S) EqualBoxes.Space h L (x h) (y h) K := by
  obtain ⟨K,q,r⟩ := price d pg
  obtain ⟨x,y,a,b,w⟩ := r L u v
  obtain ⟨H,_,m,n,e,f,k⟩ := clock d L one_pos le_rfl q a b
  refine ⟨_,_,_,(EqualBoxes.gap_large D₀ H).le,(Rate.const (EqualBoxes.length D₀)).add e,
    (Rate.const (DiameterRows.cost D₀ L)).add f,?_⟩
  intro S γ name h s pos test
  obtain ⟨p,t,z⟩ := k h S S.d (fun _ _ => le_rfl) (w pos test)
  exact boxes t s (EqualBoxes.protected_self S 1) z

end
end Voronoi.NamedRows
