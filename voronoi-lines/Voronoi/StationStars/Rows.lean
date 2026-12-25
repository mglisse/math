import Voronoi.StationStars.Transfer

/-!
# A row bound using only local comparisons
-/

namespace Voronoi.StationStars

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps Stations Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {f : Frame R3} {s : ℝ} {w : Finset S.label → ℝ}
variable {T₈ : Table S Z 8} {R₀ : Fin 8 → Set ℝ}

variable {T' : Table S Z (n*9+1)}

theorem move_step (t : Move S f D I r I' r') (m : I ∈ S.M) :
    TurnStars.Step (1/1000) D (S.r I) (normal S I r) (normal S I' r')
      (value S f I r) (value S f I' r') := by
  have v := val_le f (S:=S) I I' r r'
  refine ⟨?_,?_,v⟩
  · have a := (S.positive_r _ m).le
    linarith only [t.margin,mul_le_mul_of_nonneg_left v a,
      mul_nonneg a (norm_nonneg (normal S I r-normal S I' r'))]
  linarith only [t.turn, norm_nonneg (normal S I r-normal S I' r')]

theorem Front.both (p : Front T V E L w f G δ) (h : Right T V E w f) :
    TurnStars.Run T V E L w (read T f) (1/1000) G δ := by
  refine ⟨p.toSeen,by norm_num,fun X m => by linarith only [p.high X m,S.positive_d X m],
    p.short,p.cap,p.align,p.near,?_,fun _ m _ _ lt => Or.inl (p.band _ m _ _ lt)⟩
  intro a e m z u eq i j lt
  have t : Move S f (w (T.X i e)) (T.X i e) (T.l e).1 (T.X j z) (T.l z).1 := by
    cases a
    · exact p.left _ m _ u eq i j lt
    exact h _ m _ u eq i j lt
  exact move_step t (p.outer _ m i).mem

/-- After one row for the angle, use eight more rows to certify
the right comparisons or to discard at most L edges at a first copy. -/
theorem graph (p : Front T' V E L w f G δ)
    (test : ∀ i, Around (T'.pick (Stations.Series.test i)) V E L f)
    (pay : TurnStars.Test d n J (1/1000) G δ) :
    ThinAt V E ((n+1)*((J+1)*L)) := by
  apply drop p.toSeen test
  intro F s q
  exact pay ((p.select s (sample n)).both (p.transfer s q)) le_rfl

end
end Voronoi.StationStars
