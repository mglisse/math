import Voronoi.PinnedScale.Select

/-!
# A uniform test for a fixed choice of contact and color
-/

namespace Voronoi.PinnedScale

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps PinnedRows RadialKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → ℝ} {tag : Breadth.Keys S q} {j₀ : Fin q}

def Test (d : ℕ) (K H : ℝ) (b : ℕ) (J : ℕ → ℕ) :=
  ∀ {S : Sample R3 (some d)} {Z β : Type} {E : Finset Z} {V : Bool → Z → β} {n L q}
    {T : Table S Z n} {Y : Z → R3} {G η : ℝ} {w : Finset S.label → ℝ}
    {tag : Breadth.Keys S q} {j₀ : Fin q}, b ≤ n → H ≤ G → (∀ i ∈ S.M, H*S.d i ≤ S.r i) →
      Tagged T V E L w Y G tag j₀ η K → ThinAt V E (J L)

theorem count (d : ℕ) (big : 100 ≤ K) :
    ∃ H b J, 1 ≤ H ∧ 0 < b ∧ Test d K H b J := by
  obtain ⟨H,b,J,high,_,test⟩ := TipRows.both d big
  obtain ⟨k,pk,delay⟩ := TurnDecay.delay (by linarith only [big] : 1 ≤ K)
    (zero_lt_one.trans_le high)
  refine ⟨H,TurnDecay.span b k+2,J,high,by omega,?_⟩
  intro S Z β E V n L q T Y G η w tag j₀ many gap tall p
  obtain ⟨t,g⟩ := p.select gap high tall delay pk many
  exact test le_rfl le_rfl g

end
end Voronoi.PinnedScale
