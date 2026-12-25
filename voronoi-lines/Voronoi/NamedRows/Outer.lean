import Voronoi.NamedRows.Price

/-!
# Only the shorter radial moves require consistent names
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

theorem outer (key : Keys S w η B p) (g : 1 ≤ G) (s : 1000*B*G ≤ K) (h₀ : 1 ≤ ε*G)
    (x : Short S name w h L b J G) (y : LongTest S h L m J' ε) :
    NamedKeys.Check name S.M p h L (2*RadialKeys.slots b m) (RadialKeys.price b m J J') K := by
  intro Z β _ V E T size sync r
  obtain ⟨f,u⟩ := CoreTable.spaced (le_refl (2*RadialKeys.slots b m))
  have sz : Fintype.card Bool * (b+m+1) < RadialKeys.slots b m := Nat.lt_succ_self _
  refine LocalTilt.layers (fun e i => Fits w p T e (f i)) ?_ (Nat.succ_pos _) sz ?_
  · intro e l i
    by_cases v : Far w p T e (f i)
    · exact ⟨true,v⟩
    exact ⟨false,v⟩
  intro F sub t a fit
  rcases RadialKeys.split key g s (r.sub sub) h₀ (u.sub t).1 a fit with q|q
  · exact Log.Cut.Overlap.Thin.mono (x size (sync.sub sub) q (by omega)) (Nat.le_add_right ..)
  exact Log.Cut.Overlap.Thin.mono (y size q (by omega)) (Nat.le_add_left ..)

end
end Voronoi.NamedRows
