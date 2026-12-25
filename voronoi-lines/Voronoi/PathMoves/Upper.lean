import Voronoi.PathMoves.Limits

/-!
# Controlling both contacts by the displacement of the cell
-/

namespace Voronoi.PathMoves

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps NodeRows Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → S.label → S.label → ℝ} {r : Fin n → Z → ℝ}
variable {γ : Type} {name : S.label → S.label → γ} {π₀ : γ → S.label}
variable {s : Fin m → (Fin b ↪o Fin n)} {s₀ : Fin m → Z → Fin b}
variable {a₁ a₂ : Fin m} {u₁ u₂ : Fin b} {J' : ℕ}

theorem restrict (p : NodeRows.Bound T V E L w Y r C K) (l : F ⊆ E) (t : Fin b ↪o Fin n) :
    NodeRows.Bound (T.pick t) V F L w Y (r ∘ t) C K :=
  ⟨(p.toSeen.sub l).pick t,⟨fun _ m i => p.positive _ (l m) (t i),
    fun _ _ m _ u eq i => p.close _ _ (l m) _ (l u) eq (t i),
    fun _ _ m _ u eq _ _ lt => p.later _ _ (l m) _ (l u) eq _ _ (t.strictMono lt)⟩,
    fun _ m i => p.size _ (l m) (t i),fun _ m => p.base _ (l m),fun _ m i => p.ring _ (l m) (t i)⟩

variable (p : NodeRows.Bound T V E L w Y r C K) (cfg : Gap C G ε K)
include p cfg

theorem upper (m : e ∈ E) (u : z ∈ E) (eq : V a e = V a z) (i : Fin n) (o : Bool) :
    ‖contact T i e o-Y z‖ ≤ 5*C*r i e := by
  have t := (le_mul_of_one_le_left dist_nonneg
    (by linarith only [cfg.plenty] : 1 ≤ K)).trans (p.close _ _ m _ u eq i)
  have f := p.ring _ m i o
  rw [← dist_eq_norm]
  linarith only [dist_triangle (contact T i e o) (Y e) (Y z),t,f.hi,f.size,
    mul_le_mul_of_nonneg_right cfg.large (p.positive _ m i).le]

theorem low (m : e ∈ E) (h : 4*G*‖contact T i e a-Y e‖ ≤ r i e) :
    r i e ≤ 4*assigned T w i e := by
  have f := (p.ring _ m i a).lo
  rw [dist_eq_norm] at f
  linarith only [f,h,mul_le_mul_of_nonneg_right cfg.big (norm_nonneg (contact T i e a-Y e))]

end
end Voronoi.PathMoves
