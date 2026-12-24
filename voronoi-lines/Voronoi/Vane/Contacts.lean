import Voronoi.Vane.Aim
import Voronoi.ContactOrder.Words

/-!
# Selecting a common turn at constant weighted cost
-/

namespace Voronoi.Vane

open Finset Exponent Exponent.Nearest Departure Arena
open scoped Classical
noncomputable section

variable {f : Frame R3} {A B t r s δ K M α β ω θ : ℝ} {O X Y N P Q U V : R3}
variable {ι : Type} {L L' : ι → Site R3} {a b c d i j : ι}
variable {I : Finset ι} {u v w : Site R3}
variable {n m k h : ℕ} {l z : Fin n → ℝ} {e : Fin m ↪o Fin n} {p q : Fin n}

variable {g : Frame R3} {C D H L : ℝ} {a₁ a₂ : Fin n → ℝ}

open Timeline
variable {E₀ : Finset (ι × ι)} {d₀ : Fin n → ι × ι → ℝ} {Y₀ : Fin n → ι × ι → R3}
variable {u₀ v₀ : ι × ι → Site R3}

def cost (C n : ℕ) := C*(2*2^n)

theorem select [Fintype ι] {C : ℕ} (h : Panel E₀ f u₀ v₀ Y₀ d₀) (w : 2*m < n)
    (test : ∀ F ⊆ E₀, F.Nonempty → ∀ t : Fin (m+1) ↪o Fin n, ∀ b l z,
      Ready F b l z u₀ v₀ (Y₀ ∘ t) (d₀ ∘ t) → Cheap F C) :
    Cheap E₀ (cost C n) := by
  let code := fun a k => face f (Y₀ k a)
  have size : Fintype.card Bool * m < n := by rwa [Fintype.card_bool]
  unfold cost
  rw [←Fintype.card_bool]
  refine ContactOrder.words code size ?_
  rintro F y ⟨a,p⟩ t same
  obtain ⟨l,z,r⟩ := (h.sub y t).ready (σ:=code a (t 0)) ⟨a,p⟩
    (fun i x j => same x j a p i 0)
  exact test F y ⟨a,p⟩ t _ l z r

end
end Voronoi.Vane
