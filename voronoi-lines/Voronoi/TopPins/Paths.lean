import Voronoi.TopPins.Count

/-!
# A single exponential with a linear charge for the inner problem
-/

namespace Voronoi.TopPins

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps Stations StationStars NodeRows TopRows TopWalk AnchorRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → S.label → S.label → ℝ}
variable {D₁ a₀ t₁ : Finset S.label → ℝ} {P₀ : Stations.Data S.label} {τ : Bool}

open Tier Budget Orders

theorem by_paths {P : Short.Angles (some d)} (cfg : StationRows.Setup d b J H G δ)
    (pc : c ≤ δ) (p : Rising.Units P c ε η R 1) :
    ∃ f, Rate .height 1 f ∧ ∀ (S : Sample R3 (some d)) a t l,
      Paths.Group S c R a t → Powers.Carry S t l →
        S.M.card ≤ (support S.M).card * ((l+1)*f (levels S.n)) := by
  obtain ⟨L,h⟩ := TopCost.price d (show 1 ≤ H by linarith only [cfg.big])
  obtain ⟨f,s,y⟩ := h (slots b) (cost b J L) (Nat.succ_pos _)
  refine ⟨f,s,?_⟩
  rintro S a t l g ⟨D₁,w,u,X₀,f,p₁,q₁,s,h⟩
  obtain ⟨B,h₀⟩ := Powers.prepare p g u
  exact y s h (count cfg pc h₀ L)

end
end Voronoi.TopPins
