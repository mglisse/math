import Voronoi.StarSelect.Match

/-!
# Reducing pinned series to a test with increasing radii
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

def Test (S : Sample R3 (some d)) (c B ε H : ℝ) (L n J : ℕ) :=
  ∀ {Z β : Type} {E : Finset Z} {V : Bool → Z → β} {T : Table S Z n} {Y : Z → R3},
    Series T V E L S.d Y H → Pin T E Y H → Ready T E c B ε → Rise T V E → ThinAt V E J

def price (g : Chords.RayGrid) (n J : ℕ) := J*Fintype.card (PinnedRadii.Color g n)

theorem graph (b₀ : StarInputs.Setup S c B A K R D ε) (k₀ : StarInputs.Keys S name K)
    (p : Series T₀ V E L S.d Y H) (h : Wide H R ε)
    (r : Ready T₀ E c B ε) (sync : Synced name V E T₀.l) (pin : Pin T₀ E Y H)
    (test : Test S c B ε H L n J) : ThinAt V E (price g n J) :=
  select b₀ k₀ p h r sync pin fun _ sub t a =>
    test (p.restrict sub t) (pin.pick sub t) (r.pick sub t) a

theorem length (p : Ready T E c B ε) (a : 0 < ε) (m : e ∈ E)
    (f : S.Hit (T.X i e) (T.l e).1 (T.l e).2) :
    5*c*S.d (T.X i e) ≤ dist (contact T i e false) (contact T i e true) := by
  let O := S.Q (T.X i e) (T.l e).1
  have t := (p _ m i O 0 (mul_pos a ((S.inUnits O one_pos).positive_d _ f.mem)).le).1
  have w := (t (by rw [Bundle.translated_foot,show S.Q (T.X i e) (T.l e).1 = O from rfl,
    sub_self,norm_zero])).long
  rw [Chords.moved_d,Bundle.translated_foot,Bundle.translated_foot,dist_eq_norm,
    sub_sub_sub_cancel_right,← dist_eq_norm] at w
  exact w

end
end Voronoi.StarSelect
