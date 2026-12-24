import Voronoi.Bearing.Sandwich

/-!
# Interpolating the offset inequality without computing coefficients
-/

namespace Voronoi.Bearing

open Finset Exponent Exponent.Nearest Departure Arena
open scoped Classical
noncomputable section

variable {f : Frame R3} {A B t r s δ K M α β ω θ : ℝ} {O X Y N P Q U V : R3}
variable {ι : Type} {L L' : ι → Site R3} {a b c d i j : ι}
variable {I : Finset ι} {u v w : Site R3}
variable {n m k h : ℕ} {l z : Fin n → ℝ} {e : Fin m ↪o Fin n} {p q : Fin n}

variable {F : Fin n → ι → ℝ}

variable {C D G H : ℝ}

def Between (N P Q : R3) := ∀ V, inner ℝ N V ≤ 0 → inner ℝ Q V ≤ 0 → inner ℝ P V ≤ 0

theorem between (a : Cone f A B N α) (b : Cone f C D P β) (c : Cone f G H Q ω)
    (g : 10*α ≤ β) (h : 10*β ≤ ω) (x : Framed f A u)
    (e : inner ℝ u.u N = 0) (i : inner ℝ u.u P = 0) (j : inner ℝ u.u Q = 0) :
    Between N P Q := by
  intro V l r
  have t := sandwich a b c g h (across x (orth u V))
  rw [constant e,constant i,constant j] at t
  exact t l r

theorem Between.bound (h : Between N P Q) (V U : R3) (r : ℝ)
    (x : |inner ℝ N V| ≤ r*inner ℝ N U)
    (y : |inner ℝ Q V| ≤ r*inner ℝ Q U) :
    |inner ℝ P V| ≤ r*inner ℝ P U := by
  have a := h (V-r • U)
  have b := h (-V-r • U)
  simp only [inner_sub_right,inner_neg_right,real_inner_smul_right,sub_nonpos] at a b
  rw [abs_le]
  exact ⟨neg_le.mp (b (neg_le.mp (abs_le.mp x).1) (neg_le.mp (abs_le.mp y).1)),
    a (abs_le.mp x).2 (abs_le.mp y).2⟩

theorem Between.reverse (h : Between N P Q) : Between Q P N := fun V a b => h V b a

theorem middle (a : Cone f A B N α) (b : Cone f C D P β) (c : Cone f G H Q ω)
    (h : Between N P Q) (v : 0 ≤ r)
    (x : |inner ℝ N V| ≤ r) (y : |inner ℝ Q V| ≤ r) : |inner ℝ P V| ≤ 2*r := by
  have t := h.bound V f.N (3*r/2)
    (by linarith only [x,mul_le_mul_of_nonneg_left a.axis.1 v,v])
    (by linarith only [y,mul_le_mul_of_nonneg_left c.axis.1 v,v])
  linarith only [t,mul_le_mul_of_nonneg_left b.axis.2 v,v]

end
end Voronoi.Bearing
