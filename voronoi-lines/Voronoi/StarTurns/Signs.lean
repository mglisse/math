import Voronoi.StarTurns.Front

/-!
# Selecting one of two angular signs
-/

namespace Voronoi.StarTurns

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps RadialKeys AnchorRows StationBands StationStars
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {a₀ w : Finset S.label → ℝ} {f : Frame R3} {code : Finset S.label → S.label → Bool}
variable {τ : Bool} {T₀ : Table S Z (ShortCore.span b 5)} {t₀ : Fin b ↪o Fin (ShortCore.span b 5)}

def samples (b : ℕ) := ShortCore.span (b*9+1) 5
def size (b : ℕ) := Fintype.card Bool*samples b+1
def cost (b J L : ℕ) :=
  LocalTilt.price (size b) (Fintype.card Bool) (StationBands.price b J*L)

theorem signs {T : Table S Z (samples b)} (p : Trace T V E L Y c H)
    (q : Plan S w δ f code) (cfg : StationRows.Setup d b J M G δ) (le : M ≤ H)
    (sign : ∀ e ∈ E, ∀ i, code (T.X i e) (T.l e).1 = τ) :
    ThinAt V E (StationBands.price b J*L) := by
  obtain ⟨t,a,h⟩ := ShortCore.sample (b:=b*9+1) (k:=5)
  exact StationBands.graph (p.front q (cfg.margin.trans le) a sign) (p.long a h) cfg.test

theorem estimate {T : Table S Z (size b)} (p : Trace T V E L Y c H)
    (q : Plan S w δ f code) (cfg : StationRows.Setup d b J M G δ) (le : M ≤ H) :
    ThinAt V E (cost b J L) := by
  let color (e : Z) (i : Fin (size b)) (a : Bool) := code (T.X i e) (T.l e).1 = a
  exact LocalTilt.layers color (fun _ _ _ => ⟨_,rfl⟩) (Nat.succ_pos _ : 0 < samples b)
    (Nat.lt_succ_self _) fun _ s t a u => signs (τ:=a) (p.sub s t) q cfg le u

end
end Voronoi.StarTurns
