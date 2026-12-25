import Voronoi.PathLengths.Pairs

/-!
# The cost of spatial tests with both kinds of pairs
-/

namespace Voronoi.PathLengths

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps NodeRows PathMoves
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → S.label → S.label → ℝ} {r : Fin n → Z → ℝ}
variable {γ : Type} {name : S.label → S.label → γ} {π₀ : γ → S.label}
variable {P₀ : S.label → S.label → Prop} {x₀ y₀ : S.label} {I₀ : Fin 5 → Finset S.label}

open Tier

theorem price (d : ℕ) (pc : 1 ≤ C) (K H : ℝ) :
    ∃ R : ℝ, 2 ≤ R ∧ ∀ L, ∀ {x₀ y₀ : ℕ → ℕ},
      Rate .height 0 x₀ → Rate .height 1 y₀ →
      ∃ x y, Rate .height 0 x ∧ Rate .height 1 y ∧
        ∀ {S : Sample R3 (some d)} {γ : Type} {name : S.label → S.label → γ}
          {P₀ : S.label → S.label → Prop} {h : ℕ}, Soft.Bottom S P₀ K →
          NamedPrice.ForPairs S name (fun e => ¬P₀ e.1 e.2) H h L (x₀ h) (y₀ h) →
            NodeRows.Test S name (length S P₀) C R h L (x h) (y h) := by
  have g := large K H
  obtain ⟨R,t,f⟩ := PathMoves.price d pc (by linarith only [g] : 1 ≤ gap K H)
  refine ⟨R,t,?_⟩
  intro L x₀ y₀ r u
  obtain ⟨x,y,v,w,k⟩ := f L ((Rate.const 9).add r) u
  exact ⟨_,_,v,w,fun a b => k (Nat.add_pos_left (by decide : 0 < 9) _)
    (pairs a ((le_max_right 100 K).trans (le_max_left ..)) g (Nat.le_add_right ..)
      (le_max_right ..) (Nat.le_add_left ..) b)⟩

end
end Voronoi.PathLengths
