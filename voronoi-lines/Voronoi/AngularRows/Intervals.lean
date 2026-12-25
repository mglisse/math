import Voronoi.AngularRows.Field

/-!
# Intervals from alternate turns on a path of three edges
-/

namespace Voronoi.AngularRows

open Finset Exponent Exponent.Count Exponent.Nearest ContactOrder Endpoint StarTriples Compression CoreTable
open scoped Classical
noncomputable section

variable {d n m b h L J : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n}
variable {p : Polar.Parameters R3 h} {t : Fin m ↪o Fin n}
variable {U B : R3} {D : ℝ} {Y : Exposure.Layout S} {k : ℕ}

theorem intervals (q : Pivot T V E L K c) (g : NearAxes.Fine p c)
    (wide : 64*p.G ≤ K) (h : StarTriples.Path V T.l E e x z) (s : Spaced t) :
    ∃ A C, Polar.Intervals p A C ∧ ∀ i, ∀ u ∈ tri e x z,
      A i ≤ angle T u (t i)/8 ∧ 8*angle T u (t i) ≤ C i := by
  let R (i : Fin m) (u : Z) := angle T u (t i)
  have ne : (tri e x z).Nonempty := ⟨e,StarTriples.mem.mpr (.inl rfl)⟩
  choose v mv low using fun i => exists_min_image (tri e x z) (R i) ne
  choose y my hi using fun i => exists_max_image (tri e x z) (R i) ne
  have pos (i) : 0 < R i (v i) := (q.far _ (h.sub (mv i)) (t i)).pos
  refine ⟨fun i => R i (v i)/8,fun i => 8*R i (y i),⟨fun i => div_pos (pos i) (by norm_num),
    ?_,?_,?_⟩,?_⟩
  · intro i
    linarith only [pos i,hi i _ (mv i)]
  · intro i
    have d : R i (v i) ≤ c := (q.far _ (h.sub (mv i)) (t i)).cap
    linarith only [d,g.pos,g.mesh]
  · intro i j lt
    have h₀ : K*R i (y i) ≤ R j (v j) := q.path
      (by linarith only [wide,p.large]) h (my i) (mv j) (s.2 lt)
    have pi : 0 < R i (y i) := (q.far _ (h.sub (my i)) (t i)).pos
    linarith only [h₀,mul_le_mul_of_nonneg_right wide pi.le]
  intro i u a
  change R i (v i)/8 ≤ R i u/8 ∧ 8*R i u ≤ 8*R i (y i)
  constructor <;> linarith only [low i u a,hi i u a]

end
end Voronoi.AngularRows
