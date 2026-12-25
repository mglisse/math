import Voronoi.StationLoans.Fixed

/-!
# All choices of the first sign
-/

namespace Voronoi.StationLoans

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps StationRows LocalKeys Tier Budget
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {P₀ : Stations.Data S.label} {τ ρ : Bool}
variable {t₀ : Fin b → Fin n} {J₀ : ℕ}
variable {p : Finset S.label → R3 × ℝ} {M₀ : Finset (Finset S.label)}
variable {T' : LocalKeys.Rows S.label Z n}

def length (b : ℕ) := StationSlots.slots (StationSlots.slots b)
def cost (b J L : ℕ) := LocalTilt.price (length b) (Fintype.card Bool) (StationSlots.localCost b J L)

variable (cfg : Setup d b J H G δ) (pc : c ≤ δ) (v₀ : Loans S P₀ c ε η R)
include cfg pc v₀

theorem signs {T : Table S Z (length b)} (q : Seen T V E L)
    (box : CourseBand.Box S P₀.diam H)
    (ord : ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z →
      ∀ i j, i < j → Guard.band S (T.X i e) < Guard.band S (T.X j z)) :
    ThinAt V E (cost b J L) := by
  let A (e : Z) (i : Fin (length b)) (a : Bool) := P₀.code (T.X i e) (T.l e).1 = a
  refine LocalTilt.layers A (fun _ _ _ => ⟨_,rfl⟩) (b:=StationSlots.slots b)
    (Nat.succ_pos _) (Nat.lt_succ_self _) ?_
  intro F s t τ h
  exact fixed (τ:=τ) cfg pc v₀ ((q.sub s).pick t) box
    (fun a _ m _ u eq _ _ l => ord a _ (s m) _ (s u) eq _ _ (t.strictMono l)) h

end
end Voronoi.StationLoans
