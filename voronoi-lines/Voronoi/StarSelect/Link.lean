import Voronoi.StarSelect.Start

/-!
# Incidence at the first vertex transfers the choice of origin
-/

namespace Voronoi.StarSelect

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps RadialKeys AnchorRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {γ : Type} {name : S.label → S.label → γ} {g : Chords.RayGrid}
variable {T' : Table S Z (n+1)} {l₀ : ℕ} {O₀ : β → R3}
variable {T₀ : Table S Z (PinnedRadii.count g n+1)} {m₀ : PinnedRadii.Color g n}

def Coded (g : Chords.RayGrid) (n : ℕ) (T : Table S Z (PinnedRadii.count g n+1))
    (O : β → R3) (V : Bool → Z → β) (c B : ℝ) (e : Z) (m : PinnedRadii.Color g n) :=
  PinnedRadii.Coded g n (S.inUnits (O (V false e)) one_pos) c B
    (T.l e).1 (T.l e).2 (rest (S:=S) T e) m

theorem radii (b₀ : StarInputs.Setup S c B A K R D ε) (k₀ : StarInputs.Keys S name K)
    (p : Series T₀ V E L S.d Y H) (h : Wide H R ε) (o : Origins T₀ V E H O₀)
    (r : Ready T₀ E c B ε) (sync : Synced name V E T₀.l)
    (m : e ∈ E) (u : z ∈ E) (a : V false e = V false z)
    (f : Coded g n T₀ O₀ V c B e m₀) (w : Coded g n T₀ O₀ V c B z m₀)
    (lt : i < j) :
    1000000*S.r (rest T₀ e (PinnedRadii.takeRow m₀ i)) ≤
      S.r (rest T₀ z (PinnedRadii.takeRow m₀ j)) := by
  have t := input p h o r u
  unfold Coded at w
  rw [← a] at t w
  have eq : (T₀.l e).1 = (T₀.l z).1 := p.copies.fixed false m u a
  exact StarInputs.radii b₀ k₀ (input p h o r m) t f w (gaps p h m u a) eq
    (sync false _ m _ u a) lt

def Rise (T : Table S Z n) (V : Bool → Z → β) (E : Finset Z) :=
  ∀ e ∈ E, ∀ z ∈ E, V false e = V false z → ∀ i j, i < j →
    1000000*S.r (T.X i e) ≤ S.r (T.X j z)

end
end Voronoi.StarSelect
