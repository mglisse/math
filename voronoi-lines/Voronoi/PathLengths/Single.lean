import Voronoi.PathLengths.Data

/-!
# Testing the bottom hypothesis on one edge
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

theorem single (bot : Soft.Bottom S P₀ K) (l : K ≤ G) (v : P₀ x₀ y₀)
    (u : ∀ i, S.Hit (I₀ i) x₀ y₀)
    (m : ∀ i, TwoScales.Small S O (ShortPairs.length S (I₀ i) x₀ y₀) (I₀ i)
      (TwoScales.head a x₀ y₀))
    (t : ∀ i j, i < j → G*ShortPairs.length S (I₀ i) x₀ y₀ ≤
      ShortPairs.length S (I₀ j) x₀ y₀) : False := by
  let R (x y : S.label) := x = x₀ ∧ y = y₀
  let W : Chords.Table S 5 := fun i _ _ => I₀ i
  have b : TwoScales.Pinned S O R (ShortPairs.length S) W G a := by
    refine ⟨?_,?_,?_,?_⟩
    · rintro _ _ ⟨rfl,rfl⟩ i
      exact u i
    · rintro _ _ ⟨rfl,rfl⟩ i
      exact m i
    · rintro _ _ ⟨rfl,rfl⟩ i
      exact close (u i) (m i)
    rintro _ _ _ _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ i j lt
    exact t i j lt
  have sub : ∀ ⦃x y⦄, R x y → P₀ x y := by rintro x y ⟨rfl,rfl⟩; exact v
  have price := bot (π₀:=id) (name:=fun x _ => x) (n₀:=0) l (le_refl 5)
    R sub (le_refl 5) b
  have h := price {(x₀,y₀)} (by simp [R]) (fun _ => 1)
  simp at h

end
end Voronoi.PathLengths
