import Voronoi.StationRows.Test

/-!
# Choosing a common sign at the second contact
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

def slots (b : ℕ) := Fintype.card Bool * b + 1
def localCost (b J L : ℕ) := LocalTilt.price (slots b) (Fintype.card Bool) (J*L)

def Short (T : Table S Z n) (V : Bool → Z → β) (E : Finset Z) (P₀ : Stations.Data S.label) :=
  ∀ e ∈ E, ∀ z ∈ E, V true e = V true z → ∀ i j, 100000*len T i e ≤ P₀.diam (T.X j z)

theorem both {U : Table S Z (slots b)} (cfg : Setup d b J H G δ) (pc : c ≤ δ)
    (q₀ : Window U V E L P₀ Y c ε η R H τ) (p : Short U V E P₀) :
    ThinAt V E (localCost b J L) := by
  let A (e : Z) (i : Fin (slots b)) (a : Bool) := P₀.code (U.X i e) (U.l e).2 = a
  refine LocalTilt.layers A (fun _ _ _ => ⟨_,rfl⟩) cfg.rows (Nat.lt_succ_self _) ?_
  intro F s t ρ h
  exact StationRows.small (ρ:=ρ) cfg pc (q₀.sub s t) ⟨h,
    fun _ m _ u eq i j => p _ (s m) _ (s u) eq (t i) (t j)⟩

end
end Voronoi.StationSlots
