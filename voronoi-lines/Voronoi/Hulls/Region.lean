import Voronoi.Hulls.Positions

/-!
# What a time in the interval says about the positions of all contacts
-/

namespace Voronoi.Hulls

open Finset Exponent Exponent.Count Nearest Budget Orders Short Anchors
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i j k : Finset S.label} {x y : S.label}
variable {ι β : Type} [Fintype ι] [LinearOrder ι]
variable {A : Finset R3} {f : Grid A} {w : R3 → ℕ} {g : ι → Finset S.label} {a : ι → ι}
variable {p : ι → R3} {t u : ι} {b D C K L n m : ℕ} {X Y Z : R3}

variable (v : Positions S w g a p)
variable {E : Finset (S.label × S.label)} {r : Fin b → E → ι}

namespace Positions
include v
omit [Fintype ι]

theorem near (tiles : Tiles f S.M (feet S) S.d) (rank : Ranks f 0 w)
    (l : a t ≤ u) (h : u ≤ t) (m : X ∈ feet S (g t)) :
    dist (p u) X ≤ 512*S.d (g t) := by
  obtain ⟨Y,my,z⟩ := v.first t
  have sm := v.mem t
  obtain ⟨q,small,b⟩ := tiles.pad _ sm
  have ny := tiles.sub _ sm my
  have nx := tiles.sub _ sm m
  have nu := tiles.sub _ (v.mem u) (v.last u)
  have nt := tiles.sub _ sm (v.last t)
  have e : f.point q Y = f.point q (p u) :=
    rank.between _ (Nat.zero_le q) _ ny _ nu _ nt (z.trans (v.ordered l)) (v.ordered h)
      (b _ my _ (v.last t))
  have q₁ := f.near q _ nu
  have l' := f.near q _ nx
  rw [← e,b _ my _ m] at q₁
  linarith only [q₁,l',small,dist_triangle_left (p u) X (f.point q X)]

theorem ordered_feet (h : t < a u) {x y : R3}
    (m : x ∈ feet S (g t)) (n : y ∈ feet S (g u)) : w x < w y :=
  (v.upper _ _ m).trans_lt (v.before h _ n)

end Positions

end
end Voronoi.Hulls
