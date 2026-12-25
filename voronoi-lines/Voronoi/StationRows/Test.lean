import Voronoi.StationRows.Second

/-!
# The tests for the two possible motions of the second contact
-/

namespace Voronoi.StationRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps Stations StationStars
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {P₀ : Stations.Data S.label} {τ ρ : Bool}
variable {t₀ : Fin b → Fin n} {J₀ : ℕ}

structure Setup (d b J : ℕ) (H G δ : ℝ) : Prop where
  rows : 0 < b
  big : 10000000 ≤ H
  margin : 2*G ≤ H
  test : TurnStars.Test d b J (1/1000) G δ

theorem setup : ∃ δ H G : ℝ, 0 < δ ∧ ∀ d, ∃ b J, Setup d b J H G δ := by
  obtain ⟨δ,p,t⟩ := TurnStars.graph
  obtain ⟨G,_,test⟩ := t (g:=1/1000) p le_rfl (by norm_num)
  refine ⟨δ,max 10000000 (2*G),G,p,?_⟩
  intro d
  obtain ⟨b,J,r,f⟩ := test d
  exact ⟨b,J,r,le_max_left ..,le_max_right ..,f⟩

theorem small (cfg : Setup d n J H G δ) (pc : c ≤ δ)
    (q₀ : Window T V E L P₀ Y c ε η R H τ) (u₀ : Together T V E P₀ ρ) :
    ThinAt V E (J*L) :=
  cfg.test ((q₀.front pc cfg.margin).both (q₀.right u₀)) le_rfl

theorem large {T' : Table S Z (n*9+1)} (cfg : Setup d n J H G δ) (pc : c ≤ δ)
    (q₀ : Window T' V E L P₀ Y c ε η R H τ) (u₀ : StationBands.Long T' V E Y) :
    ThinAt V E (StationBands.price n J*L) :=
  StationBands.graph (q₀.front pc cfg.margin) u₀ cfg.test

end
end Voronoi.StationRows
