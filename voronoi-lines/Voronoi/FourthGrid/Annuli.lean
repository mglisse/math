import Voronoi.FourthGrid.Levels

/-!
# Raising the endpoints of every annulus to the fourth power
-/

namespace Voronoi.FourthGrid

open Finset Exponent.Spatial Exponent.Count Endpoint LocalRings Towers Tier
open scoped Classical
noncomputable section

variable {E α ι Z β : Type} [MetricSpace E] {S : Finset E}
variable {a c G K : ℝ} {D L b C h m : ℕ} {x y : E}
variable {A : α × α → Finset ι} {p : α → ι → E}

theorem gap (o : 1 ≤ G) (pa : 0 < a) (l : G*a ≤ c) : G*a^4 ≤ c^4 := by
  have g : G ≤ G^4 := le_self_pow₀ o (by decide)
  exact (mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ a^4)).trans
    ((mul_pow G a 4).symm.le.trans (pow_le_pow_left₀ (mul_nonneg (by linarith) pa.le) l 4))

def annuli (o : 1 ≤ G) (R : Annuli b G) : Annuli b G :=
  ⟨R.core^4,fun i => (R.lo i)^4,fun i => (R.hi i)^4,pow_pos R.core_pos _,
    fun i => pow_pos (R.lo_pos i) _,fun i => pow_le_pow_left₀ (R.lo_pos i).le (R.valid i) _,
    fun i => gap o R.core_pos (R.near i),
    fun i _ l => gap o ((R.lo_pos i).trans_le (R.valid i)) (R.gaps l)⟩

theorem ordered {V : Bool → Z → β} {R : Z → Annuli b G} (o : 1 ≤ G) (h : Ordered V R) :
    Ordered V (annuli o ∘ R) :=
  ⟨fun _ z _ l _ => gap o (R z).core_pos (h.start _ _ _ l _),
    fun _ z _ l i _ a => gap o (((R z).lo_pos i).trans_le ((R z).valid i)) (h.gaps _ _ _ l _ _ a)⟩

end
end Voronoi.FourthGrid
