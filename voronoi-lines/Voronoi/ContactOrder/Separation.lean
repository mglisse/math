import Voronoi.ContactOrder.Barrier

/-!
# The two opposite continuations force identical centers
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j l : Finset S.label} {x y : S.label}
variable {b n k q L C h m : ℕ} {R K ε s t d r δ η : ℝ}
open Endpoint Timeline
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}

open Height
variable {f v : Edge S} {c o j' : Bool} {g : Frame R3} {O N X Y T : R3} {ρ ξ ζ ω θ : ℝ}

namespace Barrier

variable {A B U V : R3} {D F x : ℝ}

theorem scalar (across : Height.h g.N (Y-X) = x • g.e)
    (s : inner ℝ (Y-X) (A-B) ≤ 0) :
    x*(inner ℝ g.e A-inner ℝ g.e B) + Height.z g.N (Y-X)*(Height.z g.N A-Height.z g.N B) ≤ 0 := by
  have eq := Height.split g.N (Y-X)
  rw [across] at eq
  rw [← eq,inner_add_left,real_inner_smul_left,real_inner_smul_left,inner_sub_right,
    inner_sub_right] at s
  exact s

theorem equal (p : 0 < d) (m : 1000*d ≤ D) (h : 1000*d ≤ F)
    (a : ‖A‖ ≤ d/100) (alt : |Height.z g.N A| ≤ d^2/100)
    (b : FarFoot g.N g.e B d) (u : FarFoot g.N (-g.e) U D) (v : FarFoot g.N g.e V F)
    (across : Height.h g.N (Y-X) = x • g.e)
    (s : inner ℝ (Y-X) (B-A) ≤ 0) (t : inner ℝ (Y-X) (U-A) ≤ 0)
    (w : inner ℝ (Y-X) (B-V) ≤ 0) : Y = X := by
  have ha := abs_real_inner_le_norm g.e A
  rw [g.norme,one_mul] at ha
  have au := u.upper (by rw [norm_neg,g.norme])
  have fu := u.front
  rw [inner_neg_left] at au fu
  have g1 := scalar across t
  have g2 := scalar across w
  have g3 := scalar across s
  have r := sq_nonneg d
  have pd : 0 < D := by linarith only [m,p]
  have pf : 0 < F := by linarith only [h,p]
  have z1 : 1000000*d^2 ≤ D^2 := by
    linarith only [pow_le_pow_left₀ (by positivity) m 2]
  have z2 : 1000000*d^2 ≤ F^2 := by
    linarith only [pow_le_pow_left₀ (by positivity) h 2]
  obtain ⟨eq,y⟩ := opposed (u:=inner ℝ g.e A-inner ℝ g.e U)
    (v:=inner ℝ g.e V-inner ℝ g.e B) (A:=Height.z g.N U-Height.z g.N A)
    (B:=Height.z g.N V-Height.z g.N B) p m h
    (by linarith only [p,b.front,(abs_le.mp ha).2,a])
    (by rw [abs_le]; constructor <;> linarith only [b.high,b.low,r,(abs_le.mp alt).1,(abs_le.mp alt).2])
    (by linarith only [a,(abs_le.mp ha).1,p,fu,m])
    (by linarith only [a,(abs_le.mp ha).2,p,au,m])
    (by linarith only [b.upper g.norme,v.front,h,p])
    (by linarith only [v.upper g.norme,b.front,h,p])
    (by linarith only [u.low,(abs_le.mp alt).2,z1,r])
    (by linarith only [v.low,b.high,z2,r]) g3
    (by linarith only [g1]) (by linarith only [g2])
  have i := Height.split g.N (Y-X)
  rw [across,eq,y,zero_smul,zero_smul,zero_add] at i
  exact sub_eq_zero.mp i.symm

end Barrier

end
end Voronoi.ContactOrder
