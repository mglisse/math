import Voronoi.Spacing.Side

/-!
# A central time and widely separated monotone observations
-/

namespace Voronoi.Spacing

open Finset Exponent Exponent.Count Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {ι : Type} [LinearOrder ι] {T U W : Finset ι}
variable {V : ι → Finset ℝ} {a b k n m h : ℕ} {K R L H w x y z : ℝ} {i j : ι}

variable {v : Fin h → Finset ℝ} {a₀ : Fin h} {t : Fin k → Fin h} {d : Annuli k K}

def steps (K : ℝ) (k : ℕ) := needed K (2*k+1)

theorem select (g : Ordered univ v) (p : 1 < K) (l : steps K k ≤ h) :
    ∃ (a₀ : Fin h) (t : Fin k → Fin h) (d : Annuli k K) (y : ℝ),
      Windows v a₀ t d y ∧ (StrictMono t ∨ StrictAnti t) := by
  let R := width (univ.biUnion v)+1
  have b : 0 < R := add_pos_of_nonneg_of_pos (nonneg _) one_pos
  obtain ⟨y,_,d,_,_,⟨a,_,core⟩,far⟩ := Spacing.choose (k:=2*k+1) g (zero_lt_one.trans p)
    (by simpa only [card_univ,Fintype.card_fin] using l) b (le_add_of_nonneg_right zero_le_one)
  choose t _ z using far
  have w : Windows v a t d y := ⟨core,z⟩
  obtain ⟨s,e,h,m⟩ := w.order g p (Nat.lt_succ_self (2*k))
  exact ⟨a,s,e,y,h,m⟩

end
end Voronoi.Spacing
