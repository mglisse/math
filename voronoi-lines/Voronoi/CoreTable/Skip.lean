import Voronoi.CoreTable.Paths

/-!
# One sequence of slope intervals for the three chosen edges
-/

namespace Voronoi.CoreTable

open Finset Exponent Exponent.Count Exponent.Nearest ContactOrder Endpoint StarTriples Compression
open scoped Classical
noncomputable section

variable {d n m b h L J : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n}
variable {p : Polar.Parameters R3 h} {t : Fin m ↪o Fin n}

theorem intervals (q : Valid T V E L K) (w : SmallFeet T E c) (g : NearAxes.Fine p c)
    (wide : 64*p.G ≤ K) (h : StarTriples.Path V T.l E e x z) (s : Spaced t) :
    ∃ A C, Polar.Intervals p A C ∧ ∀ i, ∀ u ∈ tri e x z,
      A i ≤ T.t u (t i) false/8 ∧ 8*T.t u (t i) false ≤ C i := by
  let R (i : Fin m) (u : Z) := T.t u (t i) false
  have ne : (tri e x z).Nonempty := ⟨e,StarTriples.mem.mpr (.inl rfl)⟩
  choose v mv low using fun i => exists_min_image (tri e x z) (R i) ne
  choose y my hi using fun i => exists_max_image (tri e x z) (R i) ne
  have pos (i) : 0 < R i (v i) := q.pos _ (h.sub (mv i)) _ _
  refine ⟨fun i => R i (v i)/8,fun i => 8*R i (y i),⟨fun i => div_pos (pos i) (by norm_num),
    ?_,?_,?_⟩,?_⟩
  · intro i
    linarith only [pos i,hi i _ (mv i)]
  · intro i
    have d : R i (v i) ≤ c := (w.seen _ (h.sub (mv i)) (t i)).cap
    linarith only [d,g.pos,g.mesh]
  · intro i j lt
    have h₀ : K*R i (y i) ≤ R j (v j) := q.path h (my i) (mv j) (s.2 lt) false false
    have pi : 0 < R i (y i) := q.pos _ (h.sub (my i)) _ _
    linarith only [h₀,mul_le_mul_of_nonneg_right wide pi.le]
  intro i u a
  change R i (v i)/8 ≤ R i u/8 ∧ 8*R i u ≤ 8*R i (y i)
  constructor <;> linarith only [low i u a,hi i u a]

end
end Voronoi.CoreTable
