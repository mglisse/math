import Voronoi.StationBands.Steps

/-!
# The ranges can vary between neighborhoods
-/

namespace Voronoi.StationBands

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps Stations StationStars
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {f : Frame R3} {s : ℝ} {w : Finset S.label → ℝ}
variable {T₈ : Table S Z 8} {R₀ : Fin 8 → Set ℝ}
variable {s₁ : Bool} {x₀ y₀ : S.label}

def intervals (T : Table S Z n) (E : Finset Z) (O : R3) (i : Fin n) : Set ℝ :=
  {u | ∃ e ∈ E, u = station T O i e}

theorem stage (p : Front T₈ V E L w f G δ) (l : E.Nonempty)
    (q : ∀ e ∈ E, ∀ i, Close T₈ O s i e)
    (a : ∀ e ∈ E, ∀ z ∈ E, ∀ i j, i < j → 100*len T₈ i e < len T₈ j z)
    (h : ∀ e ∈ E, ∀ z ∈ E, flag T₈ e = flag T₈ z) :
    Stage (StationStars.move T₈ O) V E L f s (intervals T₈ E O) := by
  refine ⟨shifted_seen p.toSeen O,shifted_caps p.caps O,?_,fun _ m i => (q _ m i).far,
    fun e m _ => ⟨e,m,rfl⟩,fun _ m _ u eq i _ t => advance p m u eq t (q _ m i)⟩
  intro i j lt
  obtain ⟨x,m⟩ := l
  apply Stations.ordered (u₀:=flag T₈ x j)
  · rintro _ ⟨e,v,rfl⟩ _ ⟨z,t,rfl⟩
    exact (q _ v i).gap (q _ t j) (a e v z t _ _ lt)
  rintro _ ⟨e,v,rfl⟩
  exact (q _ v j).sign.trans (congrFun (h e v x m) _)

end
end Voronoi.StationBands
