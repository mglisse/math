import Voronoi.NamedPrice.Costs

/-!
# Pinned tests for a chosen class of pairs
-/

namespace Voronoi.NamedPrice

open Finset Exponent Exponent.Count Exponent.Nearest Tier RadialKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H K M R c ε η δ ξ z : ℝ} {D₀ : DiameterRows.Scheme d}
variable {P : Sample R3 (some d) → Prop} {γ : Type} {name : S.label → S.label → γ}
variable {F F' : S.label × S.label → Prop} {J' : ℕ}

open Compression CoreTable

def ForPairs (S : Sample R3 (some d)) (name : S.label → S.label → γ)
    (F : S.label × S.label → Prop) (G : ℝ) (h L b J : ℕ) :=
  ∀ {Z β : Type} [Fintype Z] {E : Finset Z} {V : Bool → Z → β} {T : Table S Z b} {Y : Z → R3},
    LocalKeys.Size Z h → StarSelect.Synced name V E T.l →
    Series T V E L S.d Y G → AnchorRows.Trapped T E S.d Y G →
    (∀ e ∈ E, F (T.l e)) → ThinAt V E J

theorem ForPairs.all (v : ForPairs S name F G h L b J) (p : ∀ l, F l) :
    NamedRows.Bound S name S.d G h L b J :=
  fun a s x u => v a s x u (fun _ _ => p _)

theorem ForPairs.longer (v : ForPairs S name F G h L b J) (p : b ≤ n) :
    ForPairs S name F G h L n J := by
  intro Z β _ E V T Y size sync r t f
  let k := Fin.castLEOrderEmb p
  apply v size sync (r.restrict (Subset.refl E) k) _ f
  intro e m i
  obtain ⟨a,u⟩ := t _ m (k i)
  exact ⟨a,fun j => u (k j)⟩

theorem constant (b : ℕ) (g : ℕ → ℕ) (p : 0 < b)
    (t : ∀ (L h : ℕ) {S : Sample R3 (some d)}, P S →
      ∀ {γ : Type} {name : S.label → S.label → γ}, StarInputs.Keys S name K →
        NamedRows.Bound S name S.d G h L b (g L)) : Trapped P K G :=
  fun L => ⟨_,_,Rate.const b,Rate.const (g L),fun h => ⟨p,t L h⟩⟩

end
end Voronoi.NamedPrice
