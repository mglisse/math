import Voronoi.StationSlots.Motion

/-!
# The count when there is a long chord in every window
-/

namespace Voronoi.StationSlots

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps StationRows StationBands
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {P₀ : Stations.Data S.label} {τ ρ : Bool}
variable {t₀ : Fin b → Fin n} {J₀ : ℕ}
variable {s : Fin m → (Fin (k+1) ↪o Fin n)} {s₀ : Fin m → Z → Fin k}
variable {i' j' : Fin m} {q₁ q₂ : Fin k}

theorem price_long {s : Fin (b*9+1) → (Fin (slots b+1) ↪o Fin n)} (cfg : Setup d b J H G δ)
    (pc : c ≤ δ) (q₀ : Window T V E L P₀ Y c ε η R H τ) (p : Jumps T V E P₀)
    (h : EscapeRows.Windows s) (sub : F ⊆ E) (u : ∀ i, ∀ e ∈ F, ¬within T P₀ s e i) :
    ThinAt V F (StationBands.price b J*L) := by
  obtain ⟨s₀,t⟩ := beyond (Nat.succ_pos _) u
  exact StationRows.large cfg pc (choose q₀ sub h s₀) (long q₀ p sub h t)

def needed (b : ℕ) := (b*9+1)*(slots b+1)
def price (b J L : ℕ) := (b*9+1+1)*(localCost b J L + StationBands.price b J*L)

end
end Voronoi.StationSlots
