import Voronoi.WideStars.Lift

/-!
# The small chords in a fixed class of direction codes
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

def LocalBound (T : Table S Z n) (V : Bool → Z → β) (E : Finset Z) (M : ℝ) (J : ℕ) :=
  ∀ F ⊆ E, ThinCodes.ratio V F T.D M → ThinAt V F J

def Mesh (M θ : ℝ) (k : ℕ) :=
  ∃ c : ℝ → Fin k, ∀ x y, ‖x‖ ≤ M → ‖y‖ ≤ M → c x = c y → ‖x-y‖ < θ/M

theorem small (q : Ready T V E L K η) (p : Limits η M M₀) (h : 0 < n)
    (t : ChartCodes.Fine u₀ η) (v : Same T E u₀ w₀) (c : Colors T E r s)
    (b : ∀ e ∈ E, T.D e ≤ τ) (g : Check d n K η τ M θ)
    (d₀ : 0 < M₀) (s₀ : 0 < θ) (u : Mesh M₀ θ k)
    (w : LocalBound T V E M₀ J) :
    ThinAt V E (k*2+(k*2+J)) := by
  obtain ⟨l,r⟩ := checks q p h t v c b g
  obtain ⟨_,j⟩ := u
  exact capped l r (fun _ m => q.chord m) d₀ s₀ j w

end
end Voronoi.WideStars
