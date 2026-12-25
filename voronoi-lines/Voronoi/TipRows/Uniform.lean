import Voronoi.TipRows.Groups

/-!
# Uniform length for one small contact and one larger contact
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

def Test (d : ℕ) (K μ H : ℝ) (b : ℕ) (J : ℕ → ℕ) :=
  ∀ {S : Sample R3 (some d)} {Z β : Type} {E : Finset Z} {V : Bool → Z → β} {n L}
    {T : Table S Z n} {Y : Z → R3} {G : ℝ}, b ≤ n → H ≤ G →
      PinnedRows.Fan T V E L Y K G → (∀ e ∈ E, ∀ i, ¬Small T Y e i μ) → ThinAt V E (J L)

theorem uniform (d : ℕ) (big : 100 ≤ K) (pm : 0 < μ) (sm : μ ≤ 1/4) :
    ∃ H b J, Test d K μ H b J := by
  have pk : 0 < K := by linarith only [big]
  have low : 1/(2*K) ≤ 1/100 := (div_le_iff₀ (by positivity : 0 < 2*K)).mpr
    (by linarith only [big])
  obtain ⟨δ,ξ,B,b,test⟩ := MixedBlocks.uniform d
    (by linarith only [big] : 201 ≤ 2*K+403) (by positivity) low (half_pos pm)
      (by linarith only [sm])
  obtain ⟨k,⟨u⟩⟩ := LocalTilt.net (div_pos test.pos (by norm_num : (0:ℝ) < 4))
  obtain ⟨H,z⟩ := enough K B test.pin test.pos
  exact ⟨H,LocalLists.length (slots k b),cost k b,fun many high p t =>
    groups test p (z high) t u many⟩

end
end Voronoi.TipRows
