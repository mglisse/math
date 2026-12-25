import Voronoi.AnchorRows.Group

/-!
# A uniform test for observations with at least one close contact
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

def Bound (S : Sample R3 (some d)) (w : Finset S.label → ℝ) (G : ℝ) (L b J : ℕ) :=
  ∀ {Z β : Type} {E : Finset Z} {V : Bool → Z → β} {T : Table S Z b} {Y : Z → R3},
    Series T V E L w Y G → Trapped T E w Y G → ThinAt V E J

theorem test (d q : ℕ) (big : 100 ≤ K) (py : 0 < η) :
    ∃ H G b, ∃ f : ℕ → ℕ, 1 ≤ H ∧ H ≤ G ∧ 0 < b ∧
      ∀ {S : Sample R3 (some d)} {w : Finset S.label → ℝ} {tag : Breadth.Keys S q},
        PinnedScale.Law S w tag η K → (∀ i ∈ S.M, H*S.d i ≤ S.r i) →
          ∀ L, Bound S w G L b (f L) := by
  obtain ⟨H,b,f,high,pos,z⟩ := PinnedScale.count d big
  let G := max H (20000/η)
  have cfg : Ready d H G K η b f :=
    ⟨z,high,le_max_left ..,py,(div_le_iff₀' py).mp (le_max_right ..),big,pos⟩
  refine ⟨H,G,slots q b,cost q b f,high,cfg.gap,Nat.succ_pos _,?_⟩
  intro S w tag rule tall L Z β E V T Y p s
  exact groups cfg rule tall p le_rfl s

end
end Voronoi.AnchorRows
