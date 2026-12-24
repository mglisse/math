import Voronoi.Lengths.Bins

/-!
# The length condition, invariant under restrictions and changes of direction
-/

namespace Voronoi.Lengths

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
open Powers
variable {f : Frame R3} {o o' o₁ o₂ : Bool} {π : ℕ → ℕ}

def Rule (k : ℕ) (S : Sample R3 χ) := ∀ i ∈ S.M, i.card = 3 ∧ ∀ x y, S.Hit i x y →
  ShortAt S i x y → S.d i ≤ (2*S.d i/Visits.width S i i)^k*length S i x y

theorem Rule.sub (h : Rule n S) {I : Finset (Finset S.label)} (d : I ⊆ S.M) :
    Rule n (S.within I d) :=
  fun i mi => ⟨(h i (d mi)).1,fun _ _ l => (h i (d mi)).2 _ _
    ⟨d l.mem,l.left,l.right,l.ne⟩⟩

theorem stable (n : ℕ) : Flight.Stable (χ:=χ) (Rule n) := by
  constructor
  · intro S h I d
    exact h.sub d
  intro S h N i mi
  refine ⟨(h i mi).1,?_⟩
  intro x y g l
  have v : Visits.width (Bundle.orient S N) i i = Visits.width S i i := by
    apply iSup_congr
    intro w
    exact congrArg norm (Clusters.side_face S N i w.1.val w.2.val)
  rw [v,Clusters.len_face]
  rw [ShortAt,Clusters.len_face] at l
  exact (h i mi).2 x y ⟨mi,g.left,g.right,g.ne⟩ l

theorem compare (p : Measurements S a t) (mi : i ∈ S.M) (d : Range (a i) m) :
    ceiling m ≤ 2*S.d i/Visits.width S i i ∧
    2*S.d i/Visits.width S i i ≤ ceiling m^5 := by
  rw [Tilted.measured p mi]
  have pa := p.pa _ mi
  have pd := S.positive_d _ mi
  have h : 0 < a i*S.d i := mul_pos pa pd
  have v : ceiling m*a i ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_ceiling _) (by decide : (2:ℕ) ≠ 0))
      pa.le).trans d.low
  have g : 2 ≤ ceiling m^5 * a i := by
    have g₁ := mul_le_mul_of_nonneg_left d.top (Powers.pos m).le
    linarith only [g₁,d.high]
  rw [le_div_iff₀ h,div_le_iff₀ h]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_right v pd.le,pd],
    by linarith only [mul_le_mul_of_nonneg_right g pd.le]⟩

theorem shorter (p : Measurements S a t) (h : Rule n S) (d : Range (a i) m)
    (l : S.Hit i x y) (w : ShortAt S i x y) :
    S.d i ≤ Tables.power (exponent n) m*length S i x y := by
  refine ((h i l.mem).2 x y l w).trans (mul_le_mul_of_nonneg_right ?_ (length_pos l).le)
  refine (pow_le_pow_left₀ (zero_le_two.trans (ratio_low l.mem)) (compare p l.mem d).2 n).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ (one_le_ceiling _) (Nat.le_add_right _ _)

def sufficient (k : ℕ) := 50*exponent k

theorem thinner (p : Measurements S a t) (h : Rule n S) (d : Range (a i) m)
    (l : S.Hit i x y) (w : ShortAt S i x y) (fail : ¬ Tilted.Enough (sufficient n) S i) :
    Tables.power (exponent n) m^100*width S i x y ≤ S.d i := by
  have g := Tilted.fails (h _ l.mem).1 fail l w
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (le_max_of_le_left (norm_nonneg _))) g.le
  unfold Tables.power
  rw [← pow_mul]
  exact (pow_le_pow_left₀ (Powers.pos _).le (compare p l.mem d).1 _).trans
    (pow_le_pow_right₀ (one_le_two.trans (ratio_low l.mem)) (by unfold sufficient; omega))

end
end Voronoi.Lengths
