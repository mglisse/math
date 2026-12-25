import Voronoi.StarSelect.Sync

/-!
# Choosing one origin per first vertex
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

def Origins (T : Table S Z n) (V : Bool → Z → β) (E : Finset Z) (H : ℝ) (O : β → R3) :=
  ∀ e ∈ E, ∀ i j, H*dist (contact T i e false) (O (V false e)) ≤ 2*S.d (T.X j e)

theorem origins (p : Series T V E L S.d Y H) (u : Pin T E Y H) (b : 2 ≤ H) :
    ∃ O, Origins T V E H O := by
  have one (w : β) : ∃ Z₀, ∀ e ∈ E, V false e = w → ∀ i j,
      H*dist (contact T i e false) Z₀ ≤ 2*S.d (T.X j e) := by
    by_cases v : ∃ z ∈ E, V false z = w
    · obtain ⟨z,m,h⟩ := v
      refine ⟨Y z,?_⟩
      intro e k a i j
      have l := u e k i j
      have r := p.close false e k z m (a.trans h.symm) j
      rw [← dist_eq_norm] at l r
      linarith only [l,r,mul_le_mul_of_nonneg_left
        (dist_triangle (contact T i e false) (Y e) (Y z)) (by linarith only [b] : 0 ≤ H)]
    exact ⟨0,fun e m h => (v ⟨e,m,h⟩).elim⟩
  choose O k using one
  exact ⟨O,fun e m => k _ e m rfl⟩

structure Wide (H R ε : ℝ) : Prop where
  high : 2 ≤ H
  grow : R ≤ H
  small : 2 ≤ ε*H

theorem Origins.near (u : Origins T V E H O₀) (h : 2 ≤ H) (m : e ∈ E) (i j) :
    dist (contact T i e false) (O₀ (V false e)) ≤ S.d (T.X j e) := by
  linarith only [u _ m i j,mul_le_mul_of_nonneg_right h
    (dist_nonneg (x:=contact T i e false) (y:=O₀ (V false e)))]

theorem Origins.tight (u : Origins T V E H O₀) (h : Wide H R ε) (m : e ∈ E)
    (i j) (d : 0 < S.d (T.X j e)) :
    dist (contact T i e false) (O₀ (V false e)) ≤ ε*S.d (T.X j e) := by
  apply le_of_mul_le_mul_left _ (by linarith only [h.high] : 0 < H)
  linarith only [u _ m i j,mul_le_mul_of_nonneg_right h.small d.le]

end
end Voronoi.StarSelect
