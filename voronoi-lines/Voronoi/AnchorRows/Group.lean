import Voronoi.AnchorRows.Color

/-!
# The cost of choosing a contact and color
-/

namespace Voronoi.AnchorRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps RadialKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → ℝ} {tag : Breadth.Keys S q} {j₀ : Fin q}

variable {f : ℕ → ℕ} {u : Bool × Fin q}

def slots (q b : ℕ) := Fintype.card (Bool × Fin q)*b+1

def cost (q b : ℕ) (f : ℕ → ℕ) (L : ℕ) :=
  LocalTilt.price (slots q b) (Fintype.card (Bool × Fin q)) (f L)

theorem groups (cfg : Ready d H G K η b f) (rule : PinnedScale.Law S w tag η K)
    (tall : ∀ i ∈ S.M, H*S.d i ≤ S.r i) (p : Series T V E L w Y G)
    (many : slots q b ≤ n) (s : Trapped T E w Y G) : ThinAt V E (cost q b f L) := by
  let t := Fin.castLEOrderEmb many
  have high : Fintype.card (Bool × Fin q)*b < slots q b := Nat.lt_succ_self _
  refine LocalTilt.layers (fun e i => Same T w Y G tag e (t i))
    (fun _ m i => supply s tag m (t i)) cfg.pos high ?_
  intro F sub v a fit
  exact single (u:=a) cfg rule tall (p.restrict sub (v.trans t)) le_rfl
    (fun _ m i => pick (fit _ m i))

end
end Voronoi.AnchorRows
