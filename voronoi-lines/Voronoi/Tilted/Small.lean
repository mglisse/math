import Voronoi.Tilted.Round
import Voronoi.Powers.Reduced

/-!
# A narrow chord has room for an angular test
-/

namespace Voronoi.Tilted

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs Powers
variable {b : Finset S.label → ℕ}

theorem tiny {w : ℝ} (p : 2 ≤ R) (u : 0 ≤ w) (g : 1 ≤ R^n*σ)
    (l : R^(2*n+100)*w < d) : 10^16*w ≤ σ^2*d := by
  have z : 10^16 ≤ R^100 :=
    (by norm_num : (10:ℝ)^16 ≤ 2^100).trans (pow_le_pow_left₀ zero_le_two p _)
  have f := pow_le_pow_left₀ zero_le_one g 2
  rw [one_pow] at f
  calc
    _ ≤ R^100*w := mul_le_mul_of_nonneg_right z u
    _ ≤ R^100*w*(R^n*σ)^2 :=
      le_mul_of_one_le_right (mul_nonneg (pow_nonneg (zero_le_two.trans p) _) u) f
    _ = σ^2*(R^(2*n+100)*w) := by
      rw [pow_add,mul_comm 2 n,pow_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left l.le (sq_nonneg _)

def Enough (n : ℕ) (S : Sample R3 χ) (i : Finset S.label) :=
  ∀ x y, S.Hit i x y → ShortAt S i x y →
    S.d i ≤ (2*S.d i/Visits.width S i i)^(2*n+100)*width S i x y

theorem fails (sz : i.card = 3) (no : ¬Enough n S i)
    (g : S.Hit i x y) (l : ShortAt S i x y) :
    (2*S.d i/Visits.width S i i)^(2*n+100)*width S i x y < S.d i := by
  unfold Enough at no
  push Not at no
  obtain ⟨u,v,e,b,w⟩ := no
  rcases Powers.unique sz e g b l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact w
  rw [Powers.flip]
  exact w

end
end Voronoi.Tilted
