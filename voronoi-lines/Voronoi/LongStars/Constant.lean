import Voronoi.LongStars.Small

/-!
# The full test for uniformly separated contacts
-/

namespace Voronoi.LongStars

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps RadialKeys AnchorRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {γ : Type} {name : S.label → S.label → γ} {f : Frame R3}
variable {w : Finset S.label → ℝ} {code : Finset S.label → S.label → Bool}
variable {g : Chords.RayGrid} {P₀ : S.label × S.label → Prop}
variable {p : Setup d c R ε}
variable {a₀ t₁ : Finset S.label → ℝ}

theorem constant {R₀ : Sample R3 (some d) → Prop} (s : Settings p B A K D ξ)
    (u : ∀ S, R₀ S → ∃ a t, Paths.Group S ξ 0 a t ∧
      ∀ ⦃i x y⦄, S.Hit i x y → 5*c*S.d i ≤ dist (S.Q i x) (S.Q i y)) :
    NamedPrice.Trapped R₀ K p.gap := by
  apply NamedPrice.constant p.rows p.cost (Nat.succ_pos _)
  intro L h S r γ name keys
  obtain ⟨a,t,g₀,v⟩ := u S r
  exact NamedPrice.ForPairs.all (s.bound_pairs g₀ keys (isolated s g₀ v) h L) (fun _ => trivial)

end
end Voronoi.LongStars
