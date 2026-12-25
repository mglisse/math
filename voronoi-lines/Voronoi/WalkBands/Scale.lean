import Voronoi.WalkBands.Pair

/-!
# A chart determined by one normal and a dyadic length
-/

namespace Voronoi.WalkBands

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies LocalLists Endpoint ContactOrder ListCopies SmallStars
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n}
variable {F W : Finset Z} {t : Fin b ↪o Fin n} {δ τ σ R : ℝ} {a₁ a₂ : Bool}
variable {P : ListData S n K} {f : Z → Edge S}
variable {B : Scale R3} {j₀ : ℕ} {u₀ : ℝ} {M : Finset (Edge S)}

theorem components (t : dist (ListCopies.details T x) (ListCopies.details T y) ≤ c) (a) :
    ‖T.Q x a-T.Q y a‖ ≤ c ∧ ‖T.N x a-T.N y a‖ ≤ c := by
  have v : dist (T.data x a) (T.data y a) ≤ c := by
    rw [ListCopies.details, ListCopies.details,Prod.dist_eq,max_le_iff] at t
    cases a
    · exact t.1
    exact t.2
  unfold Table.data point at v
  rw [Prod.dist_eq,max_le_iff,dist_eq_norm,dist_eq_norm] at v
  exact v

theorem chart (q : Ready T V E L K η) (p : 0 < η) (s : η ≤ 1) (many : 0 < n)
    (b : ThinCodes.band E T.D c) (r : 0 < c) (cap : 1000*δ ≤ 1)
    (m : E.Nonempty) (t : Tight T E (δ*c)) :
    ∃ B : Scale R3, B.D = c ∧ Vertical T E B := by
  obtain ⟨e,h⟩ := m
  have z := one q p s many h
  let B : Scale R3 := ⟨T.N e false,z.2.1,c,r,by linarith only [z.1,(b _ h).1]⟩
  refine ⟨B,rfl,b,?_⟩
  intro w l a
  change ‖T.N w a-T.N e false‖ ≤ 9*c
  have g : ‖T.N w a-T.N w false‖ ≤ T.D w := by
    cases a
    · rw [sub_self,norm_zero]; exact (q.chord l).le
    exact (one q p s many l).2.2
  linarith only [g,(b _ l).2,(components (t _ l _ h) false).2,r,
    mul_le_mul_of_nonneg_right cap r.le,
    norm_sub_le_norm_sub_add_norm_sub (T.N w a) (T.N w false) (T.N e false)]

end
end Voronoi.WalkBands
