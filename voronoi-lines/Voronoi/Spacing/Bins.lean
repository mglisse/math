import Voronoi.Orders.Space.Append
import Voronoi.Exponent.Codes

/-!
# Finding many observations in a short real interval
-/

namespace Voronoi.Spacing

open Finset Exponent Exponent.Count Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {ι : Type} [LinearOrder ι] {T U W : Finset ι}
variable {V : ι → Finset ℝ} {a b k n m h : ℕ} {K R L H w x y z : ℝ} {i j : ι}

def bins (K : ℝ) : ℕ := ⌊2*K⌋₊+1
def index (L w x : ℝ) := ⌊(x-L)/w⌋₊

theorem close (pw : 0 < w) (a : L ≤ x) (b : index L w x = index L w y) : y ≤ x+w := by
  have l := Nat.floor_le (div_nonneg (sub_nonneg.mpr a) pw.le)
  unfold index at b
  rw [b] at l
  have z := (Nat.lt_floor_add_one ((y-L)/w)).le.trans (add_le_add_left l 1)
  rw [←div_self pw.ne',←add_div,div_le_div_iff_of_pos_right pw] at z
  linarith only [z]

theorem number (pw : 0 < w) (b : x ≤ H) (l : H-L = 2*K*w) : index L w x < bins K :=
  Nat.lt_succ_of_le (Nat.floor_mono ((div_le_iff₀ pw).mpr (by linarith only [b,l])))

omit [LinearOrder ι] in
theorem part (f : ι → ℕ) (g : ∀ i ∈ U, f i < b)
    (s : b*m < U.card) : ∃ W ⊆ U, m < W.card ∧ ∀ i ∈ W, ∀ j ∈ W, f i = f j := by
  have z : ∃ t ∈ range b, m < (U.filter fun i => f i = t).card := by
    by_contra! l
    have q := sum_le_sum l
    rw [←card_eq_sum_card_fiberwise (s:=U) (t:=range b) (f:=f)
      (fun i a => mem_range.mpr (g i a)),sum_const,card_range,smul_eq_mul] at q
    exact s.not_ge q
  obtain ⟨t,_,p⟩ := z
  exact ⟨_,filter_subset _ _,p,fun _ u _ v => (mem_filter.mp u).2.trans (mem_filter.mp v).2.symm⟩

end
end Voronoi.Spacing
