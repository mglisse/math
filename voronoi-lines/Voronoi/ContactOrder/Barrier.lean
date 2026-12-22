import Voronoi.ContactOrder.Shifted

/-!
# Three support inequalities on a common slice
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j l : Finset S.label} {x y : S.label}
variable {b n k q L C h m : ℕ} {R K ε s t d r δ η : ℝ}
open Endpoint Timeline
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}

open Height
variable {f v : Edge S} {c o j' : Bool} {g : Frame R3} {O N X Y T : R3} {ρ ξ ζ ω θ : ℝ}

namespace Barrier

variable {x z u v α β D F : ℝ}

theorem upper (p : 0 < d) (a : d/4 ≤ α) (b : |β| ≤ 3*d^2) (t : x*α+z*β ≤ 0) :
    x ≤ 12*d*|z| := by
  rcases le_total x 0 with l|l
  · exact l.trans (by positivity)
  have f := neg_le_abs (z*β)
  rw [abs_mul] at f
  apply le_of_mul_le_mul_right _ p
  linarith only [mul_le_mul_of_nonneg_left a l,t,f,mul_le_mul_of_nonneg_left b (abs_nonneg z)]

theorem lower (p : 0 < D) (a : 0 < α) (b : α ≤ 4*D) (h : D^2/8 ≤ β) (w : 0 ≤ z)
    (t : z*β ≤ x*α) : D/32*z ≤ x := by
  have v := mul_le_mul_of_nonneg_left h w
  have l : 0 ≤ x := nonneg_of_mul_nonneg_left
    ((show 0 ≤ z*(D^2/8) by positivity).trans (v.trans t)) a
  apply le_of_mul_le_mul_right _ p
  linarith only [v,t,mul_le_mul_of_nonneg_left b l]

theorem opposed (p : 0 < d) (m : 1000*d ≤ D) (h : 1000*d ≤ F)
    (a : d/4 ≤ α) (b : |β| ≤ 3*d^2)
    (tu' : D/4 ≤ u) (uu : u ≤ 4*D) (tv' : F/4 ≤ v) (vv : v ≤ 4*F)
    {A B : ℝ} (l : D^2/8 ≤ A) (r : F^2/8 ≤ B)
    (t : x*α+z*β ≤ 0) (tu : z*A ≤ x*u) (tv : -z*B ≤ x*v) : x = 0 ∧ z = 0 := by
  have y := upper p a b t
  have pd : 0 < D := by linarith only [p,m]
  have pf : 0 < F := by linarith only [p,h]
  have f : 1000*d/32*|z| ≤ x := by
    rcases le_total 0 z with w|w
    · rw [abs_of_nonneg w]
      exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [m]) w)
        (lower pd (by linarith only [pd,tu']) uu l w tu)
    rw [abs_of_nonpos w]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [h]) (neg_nonneg.mpr w))
      (lower pf (by linarith only [pf,tv']) vv r (neg_nonneg.mpr w) tv)
  have eq : |z| = 0 := le_antisymm (le_of_mul_le_mul_left (by linarith only [y,f]) p)
    (abs_nonneg z)
  rw [eq] at f y
  exact ⟨by linarith only [f,y],abs_eq_zero.mp eq⟩

end Barrier

end
end Voronoi.ContactOrder
