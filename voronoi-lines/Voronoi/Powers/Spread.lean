import Voronoi.Powers.Bounds

/-!
# Width and pressure estimates
-/

namespace Voronoi.Powers

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}

open ShortPairs

theorem limit_self (h : Bounds S m b₀') (mi : i ∈ S.M) (mx : x ∈ i) (my : y ∈ i) :
    ceiling (b₀' i)*‖side S i x y‖ ≤ 2*S.d i := by
  obtain ⟨u,mu,v,mv,l⟩ := h.thin i mi i (by rfl)
    (by rw [S.s.size _ mi]; have := S.pk; omega) x mx y my
  exact l.trans (mul_le_mul_of_nonneg_left (Aspect.span mi mu mv) zero_le_two)

namespace Bounds

variable (h : Bounds S m b₀') (p : Measurements S a t)
include h p

theorem upper (mi : i ∈ S.M) : ceiling (b₀' i)*a i ≤ 2 := by
  obtain ⟨x,mx,y,my,w⟩ := (p.band _ mi).1
  rw [one_mul] at w
  change _ ≤ ‖side S i x y‖ at w
  apply le_of_mul_le_mul_right _ (S.positive_d _ mi)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left w (pos _).le).trans (limit_self h mi mx my)

theorem angle (f : S.Hit i x y) :
    ceiling (b₀' i)*Bundle.gap (S.L x).u (S.L y).u ≤ 12 := by
  linarith only [h.upper p f.mem,
    mul_le_mul_of_nonneg_left (both p f.mem f.left f.right) (pos (b₀' i)).le]

theorem pressure (mi : i ∈ S.M) : t i ≤ ceiling (b₀' i+m)*S.d i := by
  obtain ⟨x,y,f,_⟩ := Bundle.achieved mi
  have b := (p.band _ mi).2
  have u : width S i x y ≤ a i*S.d i :=
    max_le (b x f.left y f.right) (b y f.right x f.left)
  have w := (h.wide f).trans (mul_le_mul_of_nonneg_left u (pos _).le)
  apply le_of_mul_le_mul_right _ (S.positive_d _ mi)
  calc
    _ ≤ t i*(ceiling (b₀' i+m)*(a i*S.d i)) :=
      mul_le_mul_of_nonneg_left w (p.pt _ mi).le
    _ = ceiling (b₀' i+m)*(t i*a i)*S.d i := by ring
    _ = _ := by rw [← p.size _ mi]

theorem high (mi : i ∈ S.M) : 10^25 * t i < top S m b₀' i := by
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (h.pressure p mi) (by norm_num)) ?_
  rw [← mul_assoc]
  exact mul_lt_mul_of_pos_right (above ..) (S.positive_d _ mi)

end Bounds

end
end Voronoi.Powers
