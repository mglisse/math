import Voronoi.Axial.Motion

/-!
# The long strip meets the same flow hypotheses as the angular test
-/

namespace Voronoi.Axial

open Exponent
open scoped Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : Frame E} {i j k l a b c d : Site E}
variable {u v w p q z X Y Z V : E}
variable {U m n x y s t r R D H J K L M A B C α β γ ε η θ τ σ δ ρ : ℝ}

open Set
open Angular (slice)

/-- Two strict wins, at this same viewing slope. -/
theorem corridor
    (ba : Box f b a L U η δ α t) (ca : Box f c a L U η δ α t)
    (bc : Box f b c L U η δ α t) (db : Box f d b L U η δ α t)
    (dc : Box f d c L U η δ α t)
    (low : Control f t b a c a) (high : Control f t d b d c)
    (hr : r ∈ Ioo L U) (hy : η*|y| ≤ δ*t)
    (ab : slice f b r t y = slice f a r t y)
    (cb : slice f c r t y < slice f b r t y)
    (db₀ : slice f d r t y < slice f b r t y)
    (hs : s ∈ Ioo L U) (hx : η*|x| ≤ δ*t)
    (cd : slice f d s t x = slice f c s t x)
    (bc₀ : slice f b s t x < slice f c s t x)
    (ac : slice f a s t x < slice f c s t x) :
    Angular.Corridor f a b c d L U δ α (α/η) t r := by
  refine ⟨bc.toPair,hr,⟨_,bc.width hy,ab,cb,db₀⟩,⟨_,hs,_,bc.width hx,cd,bc₀,ac⟩,
    fun hz => bc.walls hz hr hy hs hx cb bc₀,ba.up,ca.up,bc.up,db.up,dc.up,
    ?_,?_,fun {_ _} hz hw {_} unit perp => bc.projection hz hw unit perp⟩
  · intro ρ z hρ hz tie eq
    dsimp only
    rw [← neg_sub (b.foot _) (a.foot _),← neg_sub (c.foot _) (a.foot _),
      inner_neg_left,inner_neg_right,neg_neg]
    exact ba.acute ca low hρ hz eq.symm (eq.trans tie).symm
  · intro ρ z hρ hz tie eq
    exact db.acute dc high hρ hz eq (eq.trans tie)

end
end Voronoi.Axial
