import Voronoi.Assignments.Copies

/-!
# Encoding two quantities for every ordered pair
-/

namespace Voronoi.Assignments

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
open Tier Transverse
attribute [local instance] Exposure.geometry
open Copies Bundle Chords
variable {τ κ : ℝ} {β : Type}

theorem reduce (pv : Current.Profile μ V) (pz : Rate μ 0 P.labels) (b : 0 < B)
    (len : Rate μ 0 x) (sf : Rate μ (Current.extra μ+1) f)
    {Q : Sample R3 χ → Prop}
    (plan : ∀ S, Q S → ∃ s t : S.label → S.label → ℝ, ∀ U, ∀ m : U ⊆ S.M,
      ∀ {β : Type} [Fintype β] (p : β → S.label) (v : S.label → S.label → β),
      (∀ x y, p (v x y) = x) → Locked (S.within U m) v B s → Locked (S.within U m) v B t →
        Trial (S.within U m) p v (x (levels S.n)) R f) : Guard.Bound (χ:=χ) Q (Rate μ 2) := by
  obtain ⟨J,g⟩ := pow_unbounded_of_one_lt B (by norm_num : (1:ℝ) < 2)
  refine (copies (R:=R) pv pz len sf).partition (((J+2)^2)^4) ?_
  intro S h
  haveI : Nonempty S.label := Fintype.card_pos_iff.mp S.positive
  obtain ⟨s,t,r⟩ := plan S h
  obtain ⟨δ,c,m,a⟩ := marked g.le s t
  refine ⟨δ,c,m,?_⟩
  intro i l
  obtain ⟨p,v,w,read,u,k,d⟩ := encode (α:=S.label) (a i l)
  have sub : (S.piece c i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  refine ⟨S.label ×ₗ S.label,inferInstance,inferInstance,p,v,w,u,r _ sub p v k ?_ ?_⟩
  · exact locked b (Prod.fst ∘ read) fun _ m _ e _ y ne => congrArg Prod.fst (d _ m _ e _ y ne)
  exact locked b (Prod.snd ∘ read) fun _ m _ e _ y ne => congrArg Prod.snd (d _ m _ e _ y ne)

end
end Voronoi.Assignments
