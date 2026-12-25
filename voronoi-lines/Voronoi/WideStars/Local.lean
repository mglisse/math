import Voronoi.WideStars.Small

/-!
# Separating the chords of bounded absolute length
-/

namespace Voronoi.WideStars

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies LocalLists Endpoint ContactOrder ListCopies Compression SmallStars ThinCodes
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n}
variable {F W : Finset Z} {t : Fin b ↪o Fin n} {δ τ σ R : ℝ} {a₁ a₂ : Bool}
variable {P : ListData S n K} {f : Z → Edge S}
variable {M M₀ θ : ℝ} {g : ℕ} {u₀ : R3 → Fin g} {w₀ : Alphabet g}

theorem combined (q : Ready T V E L K η) (p : Limits η M M₀) (h : 0 < n)
    (t : ChartCodes.Fine u₀ η) (v : Same T E u₀ w₀) (c : Colors T E r s)
    (a : 0 < τ) (g : Check d n K η τ M θ)
    (d₀ : 0 < M₀) (s₀ : 0 < θ) (u : Mesh M₀ θ k)
    (r₀ : LocalBound T V E (4/τ) m) (w : LocalBound T V E M₀ J) :
    ThinAt V E (m+(k*2+(k*2+J))) := by
  refine ShortCore.split (fun e => τ ≤ T.D e) ?_ ?_
  · intro F l y
    refine r₀ F l ?_
    intro o e me x mx _
    rw [div_mul_eq_mul_div,le_div_iff₀ a]
    linarith only [mul_le_mul_of_nonneg_right
      (WalkBands.one q p.good p.small h (l me)).1 a.le,y x mx]
  intro F l y
  exact small (q.sub l) p h t (v.sub l) (r:=r) (s:=s)
    (fun _ i => c _ (l i)) (fun e i => (lt_of_not_ge (y e i)).le)
    g d₀ s₀ u (fun _ j => w _ (j.trans l))

end
end Voronoi.WideStars
