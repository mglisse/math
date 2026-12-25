import Voronoi.WalkBands.Axis

/-!
# Allowing four changes of the core center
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

/-- The selected observations stay fixed. Only the common core
radius is multiplied by four, with the corresponding change in gap. -/
def inflate (P : ListData S n K) : ListData S n (K/4) where
  base := P.base
  next := P.next
  A := ⟨4*P.A.core,P.A.lo,P.A.hi,mul_pos (by norm_num) P.A.core_pos,P.A.lo_pos,P.A.valid,
    fun i => by linarith only [P.A.near i],fun i j l => by
      linarith only [P.A.gaps l,P.A.lo_pos j]⟩

theorem inflated (p : Narrow P M 6 η B) (s : 4*η ≤ 1) :
    Narrow (inflate P) M 6 (4*η) B := by
  refine ⟨⟨⟨p.band,p.copies,p.core,p.outer,?_,p.length⟩,p.many,mul_pos (by norm_num) p.good,
    s,?_,?_⟩,p.low,p.high,p.vertical⟩
  · intro a e m x h d
    exact (p.adjacent a _ m _ h d).trans (show P.A.core ≤ 4*P.A.core by
      linarith only [P.A.core_pos])
  · intro i
    change 4*P.A.core ≤ 4*η*P.A.lo i
    linarith only [p.gap i]
  intro e m i
  change P.A.hi i ≤ 4*η*P.D e
  linarith only [p.long _ m i,P.A.hi_pos i]

end
end Voronoi.WalkBands
