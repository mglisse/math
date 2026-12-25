import Voronoi.PathMoves.Free

/-!
# Escape from the smallest scale suffices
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

open EscapeRows
variable (p : NodeRows.Bound T V E L w Y r C K) (cfg : Gap C G ε K)
variable (f : Free T r Y G s E s₀)
include p cfg f

theorem positive (me : e ∈ E) (i : Fin m) (a) :
    0 < RadialMoves.step (row T s s₀) Y i e a := by
  obtain ⟨j,t⟩ := f i _ me a
  exact pos_of_mul_pos_right ((p.positive _ me _).trans t)
    (mul_nonneg (by norm_num) (zero_le_one.trans cfg.big))

theorem step (win : Windows s) (m : e ∈ E) (u : z ∈ E)
    (eq : V a e = V a z) (lt : a₁ < a₂) (o a' : Bool) :
    ‖contact (row T s s₀) a₁ e o-Y z‖ ≤
      ε/16*RadialMoves.step (row T s s₀) Y a₂ z a' := by
  obtain ⟨j,t⟩ := f a₂ _ u a'
  let i := s a₁ (s₀ a₁ e)
  have w : i < s a₂ j := win lt _ _
  have g : 0 < G := zero_lt_one.trans_le cfg.big
  have v := cfg.separation (p.positive _ m i) (p.later _ _ m _ u eq _ _ w)
  exact (upper p cfg m u eq i o).trans (v.trans (mul_le_mul_of_nonneg_left
    ((div_le_iff₀' (by positivity)).mpr t.le) (div_nonneg cfg.pos.le (by norm_num))))

end
end Voronoi.PathMoves
