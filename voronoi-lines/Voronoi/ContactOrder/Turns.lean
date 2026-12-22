import Voronoi.ContactOrder.Chords

/-!
# Either all incident chords are comparable or radial motion is small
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

/-- The order on the two ends of the edge is kept throughout. -/
structure Coded (P : ListData S b K) (H : Finset (Edge S)) (L : ℕ) (η : ℝ)
    : Prop extends Far P H L η where
  axes : ∀ a, ∀ e ∈ H, ∀ w ∈ H, ‖P.chordDir e a-P.chordDir w a‖ ≤ η
  directions : ∀ a, ∀ e ∈ H, ∀ w ∈ H, ∀ k j, ‖P.ray e k a-P.ray w j a‖ ≤ η

/-- All the edges will use the same end for timing a displacement. -/
def transverse (P : ListData S b K) (H : Finset (Edge S)) (η : ℝ) (a : Bool) :=
  ∀ e ∈ H, ∀ k, |inner ℝ (P.ray e k a) (P.chordDir e a)| ≤ 26*η ∧
    |P.r1 e k-P.r0 e| * P.D e ≤ 124*η*‖P.V e k a‖

theorem close_inner {X Y T U : R3} (p : ‖X‖ = 1) (q : ‖U‖ = 1)
    (v : ‖X-Y‖ ≤ η) (h : ‖T-U‖ ≤ η) :
    inner ℝ X T ≤ inner ℝ Y U+2*η := by
  have t := abs_real_inner_le_norm X (T-U)
  have f := abs_real_inner_le_norm (X-Y) U
  rw [inner_sub_right,p,one_mul] at t
  rw [inner_sub_left,q,mul_one] at f
  linarith only [v,h,(abs_le.mp t).2,(abs_le.mp f).2]

namespace Coded

variable (u : Coded P H L η)
include u

theorem sub (d : F ⊆ H) : Coded P F L η :=
  ⟨u.toFar.sub d,fun a _ h _ g => u.axes a _ (d h) _ (d g),
    fun a _ h _ g => u.directions a _ (d h) _ (d g)⟩

theorem normal_motion (h : e ∈ H) (g : w ∈ H) (p : side a e = side a w)
    (diff : P.D w ≤ η * P.D e) (l : z ∈ H) (k) :
    |inner ℝ (P.ray z k a) (P.chordDir z a)| ≤ 26*η := by
  have x := close_inner (u.unit_ray g k a) (u.unit_chord l a)
    (u.directions a _ g _ l k k) (u.axes a _ g _ l)
  have y := close_inner (u.unit_ray l k a) (u.unit_chord g a)
    (u.directions a _ l _ h k k) (u.axes a _ l _ g)
  rw [abs_le]
  exact ⟨by linarith only [x,u.behind h g p diff k],
    by linarith only [y,u.ahead h g p diff k,u.good]⟩

theorem crossing (h : e ∈ H) (g : w ∈ H) (p : side a e = side a w)
    (diff : P.D w ≤ η*P.D e) : transverse P H η a := by
  intro z l k
  have t := u.normal_motion h g p diff l k
  refine ⟨t,?_⟩
  have c := u.precision l k a
  have j : |inner ℝ (P.V z k a) (P.chordDir z a)| ≤ 26*η*‖P.V z k a‖ := by
    conv => lhs; arg 1; lhs; rw [u.ray_eq l k a]
    rw [real_inner_smul_left,abs_mul,abs_of_nonneg (norm_nonneg _),mul_comm]
    exact mul_le_mul_of_nonneg_right t (norm_nonneg _)
  have f : |(P.r1 z k-P.r0 z)*(P.D z/P.r0 z)| ≤ 62*η*‖P.V z k a‖ := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp j).1,(abs_le.mp j).2,(abs_le.mp c).1,(abs_le.mp c).2]
  rw [← mul_div_assoc,abs_div,abs_of_pos (u.pos l),abs_mul,abs_of_pos (u.positive l),
    div_le_iff₀ (u.pos l)] at f
  have y := mul_le_mul_of_nonneg_left (u.start l).2 (mul_nonneg u.good.le (norm_nonneg (P.V z k a)))
  linarith only [f,y]

end Coded

end
end Voronoi.ContactOrder
