import Voronoi.RaySteps.Data

/-!
# Two radius comparisons for a graph of outward rays
-/

namespace Voronoi.RaySteps

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression Towers LocalLists StationWalks ContactOrder OppositeRays
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F H W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N O P Q B : R3} {t : Fin b ↪o Fin n} {σ : Bool → Bool}
variable {f : Frame R3} {I I' : Finset S.label} {l l' : S.label}
variable {ε c₀ : ℝ} {w : Fin n → Z → Bool → ℝ}

/-- A radius can decrease on changing the pair. Growth on the
same pair is strong enough to absorb this factor. -/
structure Bounds (T : Table S Z n) (V : Bool → Z → β) (E : Finset Z) : Prop where
  cross : ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z →
    ∀ i j, i < j → S.r (T.X i e) ≤ 16*S.r (T.X j z)
  same : ∀ e ∈ E, ∀ i j, i < j → 256*S.r (T.X i e) ≤ S.r (T.X j e)

theorem direct (p : Seen T V E L)
    (u : ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z →
      ∀ i j, i < j → 256*S.r (T.X i e) ≤ S.r (T.X j z)) : Bounds T V E := by
  refine ⟨?_,fun _ m => u false _ m _ m rfl⟩
  intro a e m z l eq i j lt
  linarith only [u _ _ m _ l eq i j lt,S.positive_r _ (p.outer _ m i).mem]

theorem Rays.transverse (p : Rays T V E L U w ε)
    (d₀ : Diameters T V E w ε) (cfg : Narrow A ε) (g : TransverseCap.Modulus G A)
    (tr : Nearby.Turning G S) (cap : Breadth.Common S 1) : Bounds T V E := by
  constructor
  · intro a e m z l eq i j lt
    have q := p.sweep d₀ m l eq lt
    exact q.shared_gap cfg g (tr _ q.old) (cap _ q.old _ q.shared _ q.new _ q.left)
  intro e m i j lt
  have q := p.sweep d₀ m m (a:=false) rfl lt
  exact q.increase cfg g (tr _ q.old) (cap _ q.old _ q.shared _ q.new _ q.left)
    (p.outer _ m i).right

end
end Voronoi.RaySteps
