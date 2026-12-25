import Voronoi.LongStars.Reverse

/-!
# A pinned endpoint and angular sign at constant cost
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

theorem select {T : Table S Z p.rows}
    (z₀ : StarInputs.Setup S c B A K R D ε) (keys : StarInputs.Keys S name K)
    (plan : StarTurns.Plan S w p.δ f code)
    (s : Series T V E L S.d Y p.gap) (r : StarSelect.Ready T E c B ε)
    (sync : StarSelect.Synced name V E T.l) (pin : Trapped T E S.d Y p.gap) :
    ThinAt V E (p.cost L) := by
  have high : Fintype.card Bool * p.entries < p.rows := Nat.lt_succ_self _
  have low : 0 < p.entries := Nat.succ_pos _
  refine LocalTilt.layers (Stays T S.d Y p.gap) pin low high ?_
  intro F sub t a fit
  exact single (p:=p) (a:=a) z₀ keys plan (s.restrict sub t) (r.pick sub t) (sync.sub sub)
    (fun _ m i j => fit _ m i (t j))

def Eligible (S : Sample R3 (some d)) (c B ε : ℝ) (P : S.label × S.label → Prop) :=
  ∀ ⦃i x y⦄, S.Hit i x y → P (x,y) → Soft.Outer S c B ε i x y

end
end Voronoi.LongStars
