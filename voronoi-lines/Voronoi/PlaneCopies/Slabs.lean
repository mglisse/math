import Voronoi.PlaneCopies.Projection

/-!
# The slab estimate with multiplicity at both ends
-/

namespace Voronoi.PlaneCopies

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies Compression Exposure.Flow Towers
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N : R3} {t : Fin b ↪o Fin n}

def distance (h : ℕ) := LocalTravel.hops (11*rounds h+1)
def count (d m h : ℕ) := SlidePrice.need (rounds h) (SlicePlans.loss d m)
def price (d m h : ℕ) := 16 * SlidePrice.price (count d m h) (rounds h)

theorem slabs [Fintype Z] (p : Seen T V E L)
    (u : ‖U‖ = 1) (paths : LinearSlice.Paths m) (many : count d m h ≤ n)
    (lim : logStar (Fintype.card (Bool × Z))+2 ≤ rounds h)
    (w : Separated T V E U (distance h)) :
    ThinAt V E ((L+1)^2 * price d m h) := by
  let t := Fin.castLEOrderEmb many
  have g : Separated (T.pick t) V E U (distance h) :=
    fun _ _ c _ _ l => w c (t.strictMono l)
  have q := p.pick t
  refine GraphCopies.classes q.copies ?_
  intro F l a
  refine (q.sub l).roles ?_
  intro J j r s ne colors
  have f : Simple V (T.pick t).l J := fun o x m y n => a o x (j m) y (j n)
  exact simple ((q.sub l).sub j) f ne colors u paths le_rfl lim ((g.sub l).sub j)

end
end Voronoi.PlaneCopies
