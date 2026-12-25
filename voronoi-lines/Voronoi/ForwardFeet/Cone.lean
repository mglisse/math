import Voronoi.ForwardFeet.Speed

/-!
# Stability under a small rotation of the direction
-/

namespace Voronoi.ForwardFeet

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable ContactOrder
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N : R3} {t : Fin b ↪o Fin n}
variable {c₀ σ ξ : ℝ} {a₁ a₂ : Bool} {B : R3}

variable (q : Valid T V E L K)
include q

theorem advance (g : Scale c η) (p : Short T E η) (m : e ∈ E)
    (w : Large T c e i) (a : Bool) (fit : ‖T.R e i false-N‖ ≤ η) :
    30*η*T.t e i false ≤ inner ℝ (T.U e i a) N := by
  have v := (real_inner_le_norm (T.U e i a) (T.R e i false-N)).trans
    (mul_le_mul (feet q m i a) fit (norm_nonneg _)
      (mul_nonneg (by norm_num) (q.pos _ m _ _).le))
  rw [inner_sub_right] at v
  linarith only [v,speed q g p m w a,mul_pos g.step (q.pos e m i false)]

theorem sector (g : Scale c η) (p : Short T E η) (many : 0 < n) (ne : E.Nonempty)
    (w : ∀ e ∈ E, ∀ i, Large T c e i)
    {A : LocalTilt.Net k η} {u : Fin k} (same : ∀ e ∈ E, ∀ i, A.code (T.R e i false) = u) :
    ∃ N, ‖N‖ = 1 ∧ Advance T E η N := by
  obtain ⟨x,m⟩ := ne
  let j : Fin n := ⟨0,many⟩
  have v : ‖T.R x j false‖ = 1 := Frame.dir_unit (q.pos x m j false)
  refine ⟨_,v,fun e b i a => advance q g p b (w e b i) a ?_⟩
  exact A.close _ _ (Frame.dir_unit (q.pos e b i false)) v
    ((same e b i).trans (same x m j).symm)

end
end Voronoi.ForwardFeet
