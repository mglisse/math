import Voronoi.NamedRows.Total
import Voronoi.NamedRings.Price
import Voronoi.BandCost.Layers

/-!
# Two fields can be read from names in a bounded partition
-/

namespace Voronoi.NamedPrice

open Finset Exponent Exponent.Count Exponent.Nearest Tier RadialKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H K M R c ε η δ ξ z : ℝ} {D₀ : DiameterRows.Scheme d}
variable {P : Sample R3 (some d) → Prop} {γ : Type} {name : S.label → S.label → γ}

def Labeled (S : Sample R3 (some d)) (K : ℝ) :=
  ∃ (κ : Type) (_ : LinearOrder κ) (_ : Fintype κ)
    (π₀ : κ → S.label) (name : S.label → S.label → κ) (w : Finset S.label → Finset κ),
    Copies.Names S.M π₀ name w ∧ Fintype.card κ ≤ S.n^2 ∧ StarInputs.Keys S name K

def Hereditary (P : Sample R3 (some d) → Prop) :=
  ∀ S, P S → ∀ I (s : I ⊆ S.M), P (S.within I s)

theorem label (p : 0 < K)
    (a : Copies.Consistent S.M (Copies.tags K (Chords.slope S) (Chords.volume S))) :
    Labeled S K := by
  haveI : Nonempty S.label := Fintype.card_pos_iff.mp S.positive
  obtain ⟨π₀,v,w,read,u,_,t⟩ := Copies.encode (α:=S.label) a
  refine ⟨S.label ×ₗ S.label,inferInstance,inferInstance,π₀,v,w,u,?_,?_,?_⟩
  · rw [Fintype.card_congr (ofLex : S.label ×ₗ S.label ≃ S.label × S.label),
      Fintype.card_prod,sq]
  · exact Copies.locked p (Prod.fst ∘ read) fun _ m _ e _ y ne => congrArg Prod.fst (t _ m _ e _ y ne)
  exact Copies.locked p (Prod.snd ∘ read) fun _ m _ e _ y ne => congrArg Prod.snd (t _ m _ e _ y ne)

end
end Voronoi.NamedPrice
