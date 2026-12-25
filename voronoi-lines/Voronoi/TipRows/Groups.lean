import Voronoi.TipRows.Graph

/-!
# Selecting compatible directions before choosing a common axis
-/

namespace Voronoi.TipRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps PinnedRows TipView
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {s : Fin m ↪o Fin n}

def slots (k b : ℕ) := Fintype.card (Code k)*b+1

def cost (k b L : ℕ) := LocalTilt.price (slots k b) (Fintype.card (Code k)) ((L+1)^2 * (16*2))

theorem groups (test : MixedBlocks.Test d (2*K+403) (1/(2*K)) (μ/2) δ ξ B b)
    (p : PinnedRows.Fan T V E L Y K G) (h : Enough K G δ ξ B)
    (big : ∀ e ∈ E, ∀ j, ¬Small T Y e j μ) (u : LocalTilt.Net k (ξ/4))
    (many : LocalLists.length (slots k b) ≤ n) : ThinAt V E (cost k b L) := by
  obtain ⟨s,i,l,g⟩ := LocalLists.sample many
  have high : Fintype.card (Code k)*b < slots k b := Nat.lt_succ_self _
  refine LocalTilt.layers (fun e j a => tag u T l (s j) e = a)
    (fun _ _ _ => ⟨_,rfl⟩) test.steps high ?_
  intro F sub t a fit
  exact graph test p h sub (spaced g t) big u a fit

end
end Voronoi.TipRows
