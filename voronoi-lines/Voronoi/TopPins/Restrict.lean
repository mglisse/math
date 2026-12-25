import Voronoi.TopTurns.Price

/-!
# Restricting to a choice of endpoint and sign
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

theorem restrict (p : Tight T V E L D₁ w Y H) (s : F ⊆ E) (t : Fin b ↪o Fin n) :
    Tight (T.pick t) V F L D₁ w Y H := by
  refine ⟨⟨(p.toSeen.sub s).pick t,fun _ m i => p.start _ (s m) (t i),fun _ m => p.base _ (s m),
    fun _ m i => p.near _ (s m) (t i),fun _ _ m _ u eq i => p.close _ _ (s m) _ (s u) eq (t i),
    fun _ _ m _ u eq _ _ lt => p.later _ _ (s m) _ (s u) eq _ _ (t.strictMono lt),?_⟩,
    fun _ m => p.other _ (s m),fun _ _ m _ u eq _ _ lt =>
      p.across _ _ (s m) _ (s u) eq _ _ (t.strictMono lt)⟩
  intro e m i
  obtain ⟨a,h⟩ := p.stays _ (s m) (t i)
  exact ⟨a,fun j => h (t j)⟩

end
end Voronoi.TopPins
