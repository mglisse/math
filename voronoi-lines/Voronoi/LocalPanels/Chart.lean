import Voronoi.LocalPanels.Order

/-!
# A local geometric test using a common list of observed normals
-/

namespace Voronoi.LocalPanels

open Finset Exponent Exponent.Nearest Departure Arena Reach Timeline Endpoint LocalForks
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {γ : Type}
variable {E V : Finset (γ × γ)} {L : γ → S.label} {M k n m : ℕ}
variable {s : Bool} {A B C D : γ × γ} {f : Frame R3} {l z : Fin n → ℝ}
variable {σ : ℝ} {Y : Fin n → γ × γ → R3} {d : Fin n → γ × γ → ℝ}
variable {W : S.label → Site R3}

structure Chart (V : Finset (γ × γ)) (L : γ → S.label)
    (Y : Fin n → γ × γ → R3) (s : Bool) (σ : ℝ) (M k : ℕ) (f : Frame R3)
    (l z : Fin n → ℝ) (d : Fin n → γ × γ → ℝ) : Prop where
  ready : Vane.Ready V f l z (Kite.left S L) (Kite.right S L) Y d
  sign : |σ| = 1
  count : Medians.Multiplicity V L M
  stop : ∀ G, Advice S f l z (origins S) G → ∀ t : Fin k ↪o Fin n,
    ∀ ⦃A B C D⦄, Medians.Fork V L s (signed σ G ∘ t) A B C D → False

def Covered (E : Finset (γ × γ)) (L : γ → S.label) (Y : Fin n → γ × γ → R3)
    (s : Bool) (σ : ℝ) (M k : ℕ) :=
  ∀ V ⊆ E, Patch V → ∃ f l z d, Chart V L Y s σ M k f l z d

theorem Chart.check (t : Chart V L Y s σ M k f l z d)
    (a : LocalAdvice.Fits S f l z (origins S) W) :
    Medians.Multiplicity V L M ∧ Check V L s (relation L Y s σ W) k :=
  ⟨t.count,_,a.advice.sign t.sign,compared t.ready a t.sign,t.stop _ a.advice⟩

end
end Voronoi.LocalPanels
