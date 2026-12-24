import Voronoi.SoftTests.Encoded

/-!
# Paying for slope and volume classes
-/

namespace Voronoi.SoftTests

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
open Tier (Rate)
attribute [local instance] Exposure.geometry
open Breadth Paths Copies ShortPairs Soft
variable {r κ : ℝ}

theorem model_count (pv : Current.Profile μ V) (pz : Rate μ 0 P.labels)
    (d : Chords.Parameters P c B A J r) (pc : 1 ≤ C)
    (pe : 0 < η) (le : η ≤ c^2/10000) {Q : Sample R3 χ → Prop}
    (plan : ∀ S, Q S → ∀ U, ∀ h : U ⊆ S.M, Built P c B η C K (S.within U h)) :
    Guard.Bound (χ:=χ) Q (Rate μ 2) := by
  obtain ⟨D,g⟩ := pow_unbounded_of_one_lt J (by norm_num : (1:ℝ) < 2)
  refine (encoded (K:=K) pv pz d pc pe le).partition (((D+2)^2)^4) ?_
  intro S h
  haveI : Nonempty S.label := Fintype.card_pos_iff.mp S.positive
  obtain ⟨δ,c,m,a⟩ := marked g.le (Chords.slope S) (Chords.volume S)
  refine ⟨δ,c,m,?_⟩
  intro i l
  obtain ⟨p,v,w,read,u,k,b⟩ := encode (α:=S.label) (a i l)
  have sub : (S.piece c i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  refine ⟨plan S h _ sub,S.label ×ₗ S.label,inferInstance,inferInstance,p,v,w,u,k,?_,?_⟩
  · exact locked d.room.pk (Prod.fst ∘ read) fun _ m _ e _ y ne =>
      congrArg Prod.fst (b _ m _ e _ y ne)
  exact locked d.room.pk (Prod.snd ∘ read) fun _ m _ e _ y ne =>
    congrArg Prod.snd (b _ m _ e _ y ne)

end
end Voronoi.SoftTests
