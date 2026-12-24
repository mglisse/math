import Voronoi.Arena.Offset

/-!
# A strict pair gives an axial hit with only one additional offset
-/

namespace Voronoi.Arena

open Finset Exponent Exponent.Nearest Departure
open scoped Classical
noncomputable section

variable {f : Frame R3} {A B t r s δ K M α θ : ℝ} {O X Y N P Q : R3}
variable {ι : Type} {L L' : ι → Site R3} {a b c d i j : ι}
variable {I V : Finset ι} {u v w : Site R3}
variable {n m k h : ℕ} {l z : Fin n → ℝ} {e : Fin m ↪o Fin n} {p q : Fin n}

def Target (f : Frame R3) (A B : ℝ) (O : R3) (a b c d : Site R3) :=
  ∃ t ∈ Set.Icc A B, ∃ r x,
    Axial.Hit f (a.inUnits O 1) (b.inUnits O 1) (c.inUnits O 1) (d.inUnits O 1)
      (1000*tolerance) (1000*tolerance) t r x

theorem View.target {d : Site R3} (v₀ : View f A B O X u v w)
    (tie : u.score X = v.score X) (c : w.score X < u.score X)
    (d₀ : d.score X < u.score X) :
    Target f A B O u v w d := by
  let r := depth f O X
  let t := side f O X/r
  let x := inner ℝ (X-O) f.e / r
  have p : 0 < r := v₀.ray.pos
  have pt := mul_pos (by norm_num : (0:ℝ) < 1000) tuned.pos
  have E : X-O = r • f.V t x := f.coordinates rfl p
  have h {i : Site R3} (a : Fits f O X i) : ‖(i.inUnits O 1).p‖ ≤ 1000*tolerance*r*t := by
    simp only [Site.inUnits,inv_one,one_smul,t,mul_assoc,mul_div_cancel₀ _ p.ne']
    rw [←mul_assoc]
    exact le_of_lt a
  refine ⟨t,Set.Ioo_subset_Icc_self v₀.ray.slope,r,x,p,?_,h v₀.first,h v₀.second,
    h v₀.middle,?_,?_,?_⟩
  · rw [abs_mul,abs_of_pos pt]
    apply mul_le_mul_of_nonneg_left _ pt.le
    unfold x
    rw [abs_div,abs_of_pos p]
    exact div_le_div_of_nonneg_right v₀.ray.axial.le p.le
  · rw [Angular.slice,Angular.slice,←E,←sub_eq_zero,Axial.score_sub,sub_eq_zero]
    exact tie.symm
  · rw [Angular.slice,Angular.slice,←E,←sub_pos,Axial.score_sub,sub_pos]
    exact c
  rw [Angular.slice,Angular.slice,←E,←sub_pos,Axial.score_sub,sub_pos]
  exact d₀

end
end Voronoi.Arena
