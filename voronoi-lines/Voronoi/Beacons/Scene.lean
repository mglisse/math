import Voronoi.Beacons.Neighbors

/-!
# A common scale for all the marks in a neighborhood
-/

namespace Voronoi.Beacons

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs
variable {b : Finset S.label → ℕ}
open Stations Midpoints
variable {f : Frame R3} {o : Bool} {P₀ : R3} {a₁ b₁ δ₁ : ℝ}
variable {o' : Bool}
open Rails Barriers

structure InRange (S : Sample R3 χ) (i : Finset S.label) (x y : S.label)
    (A : ℝ) (O : R3) (ρ : ℝ) : Prop where
  upper : ScaleLe A 3 (length S i x y) ρ
  lower : ScaleLe A 3 ρ (length S i x y)
  close : ScaleLe A 3 ‖S.Q i x-O‖ ρ

theorem at_self (e : S.Hit i x y) (l : 1 ≤ A) :
    InRange S i x y A (S.Q i x) (length S i x y) := by
  have g : ScaleLe A 3 (length S i x y) (length S i x y) :=
    le_mul_of_one_le_left (length_pos e).le (one_le_pow₀ l)
  exact ⟨g,g,by rw [sub_self,norm_zero]; exact (length_pos e).le.trans g⟩

theorem at_neighbor (d : Near S t i j x y v) (p : Thin S a t i x y B)
    (q : Thin S a t j x v C) (h : B ≤ A) (g : C ≤ A) :
    InRange S j x v A (S.Q i x) (length S i x y) :=
  ⟨d.size p h,d.symm.size q g,d.move p h⟩

namespace InRange
variable (p : InRange S i x y A O ρ) (q : InRange S j x v A O ρ)
include p

theorem move (h : 10^50 ≤ A) (l : 0 < ρ) (q : InRange S j x v A O ρ) :
    10*‖S.Q j x-S.Q i x‖ ≤ A^5*ρ := by
  have b : 1 ≤ A := le_trans (by norm_num) h
  have f : 20 ≤ A^2 := le_trans (le_trans (by norm_num) h) (le_self_pow₀ b (by decide))
  have s := mul_le_mul_of_nonneg_right f
    (mul_nonneg (pow_nonneg (zero_le_one.trans b) 3) l.le)
  have e := p.close
  have e' := q.close
  unfold ScaleLe at e e'
  linarith only [e,e',s,norm_sub_rev O (S.Q i x),norm_sub_le_norm_sub_add_norm_sub
    (S.Q j x) O (S.Q i x)]

theorem view (d : Thin S a t i x y B) (h : B ≤ A) (l : 0 < ρ) :
    View S a i x y (A^5*ρ) (A^10) := by
  have b := d.one.trans h
  have g := zero_le_one.trans b
  have m : ScaleLe A 1 (S.d i) (length S i x y) := d.to_chord.grow d.pos.le h d.pl.le
  have w : ScaleLe A 1 (S.d i) (a i*S.d i) := d.to_width.grow d.pos.le h d.ph.le
  have z : ScaleLe A 4 ρ (a i*S.d i) := p.lower.trans g
    (le_trans (show length S i x y ≤ S.d i from Aspect.span d.hit.mem d.hit.left d.hit.right) w)
  refine ⟨d.hit,(m.trans g p.upper).step b (by decide) l.le,?_,?_⟩
  · have u := z.step b (n:=5) (by decide) d.ph.le
    apply le_trans (mul_le_mul_of_nonneg_left u (pow_nonneg g 5))
    rw [← mul_assoc,← pow_add]
  have u := p.lower.step b (n:=5) (by decide) d.pl.le
  apply le_trans (mul_le_mul_of_nonneg_left u (pow_nonneg g 5))
  rw [← mul_assoc,← pow_add]

end InRange

end
end Voronoi.Beacons
