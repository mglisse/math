import Voronoi.StationSeries.Direct

/-!
# Choosing the pinned side and its sign
-/

namespace Voronoi.StationSeries

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps StationRows RadialKeys AnchorRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {P₀ : Stations.Data S.label} {τ ρ : Bool}
variable {t₀ : Fin b → Fin n} {J₀ : ℕ}
variable {w : Finset S.label → ℝ} {a₁ : Bool}

def slots (b : ℕ) := Fintype.card (Bool × Bool) * steps b + 1
def cost (b J L : ℕ) := LocalTilt.price (slots b) (Fintype.card (Bool × Bool)) (StationSlots.price b J L)

theorem supply (v : Trapped T E P₀.size Y H) (m : e ∈ E) (i) :
    ∃ a, Side T P₀ Y H e i a := by
  obtain ⟨a,u⟩ := v _ m i
  exact ⟨(a,P₀.code (T.X i e) (T.label e a)),u,rfl⟩

variable (cfg : Setup d b J H G δ) (pc : c ≤ δ) (plan : Stations.Plan S c ε η R P₀)
include cfg pc plan

theorem sides {U : Table S Z n} (r : Series U V E L P₀.size Y H)
    (t : Fin (steps b) ↪o Fin n) (a : Bool × Bool)
    (same : ∀ e ∈ E, ∀ i, Side U P₀ Y H e (t i) a) :
    ThinAt V E (StationSlots.price b J L) := by
  have p := r.restrict (Subset.refl _) t
  obtain ⟨a,h⟩ := a
  cases a
  · exact direct (τ:=h) cfg pc plan p
      (fun _ m i j => (same _ m i).1 (t j)) (fun _ m i => (same _ m i).2)
  exact flip_thin (direct (τ:=h) cfg pc plan (series p)
    (fun _ m i j => (same _ m i).1 (t j)) (fun _ m i => (same _ m i).2))

end
end Voronoi.StationSeries
