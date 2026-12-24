import Voronoi.Chords.Varying

/-!
# An inverse power suffices for the angular and moving tests
-/

namespace Voronoi.Chords

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle Copies
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N T X Y U V W O : R3} {a b d m r s c θ τ ε δ σ h t A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}

def margin (K : ℝ) := 10000000000000000000000000*(1+K)
def request (a K : ℝ) := margin K/a^8
def allowance (a : ℝ) := a^4/100000000000000

theorem lower_margin (p : 0 < K) : 10000000000000000000000000 ≤ margin K := by
  unfold margin
  linarith only [p]

theorem request_one (p : 0 < a) (l : a ≤ 1) (k : 0 < K) : 1 ≤ request a K := by
  rw [request,le_div_iff₀ (pow_pos p 8)]
  linarith only [pow_le_one₀ p.le l (n:=8),lower_margin k]

theorem cone_bound (p : 0 < a) (l : a ≤ 1) :
    cone (16/a)*a^2 ≤ 1000000000 := by
  unfold cone coef
  field_simp
  linarith only [l]

theorem falling (p : 0 < a) (l : a ≤ 1) (d : 0 < δ) (k : 0 < K) :
    Fall a δ K (request a K) := by
  refine ⟨d,k,request_one p l k,?_,?_⟩
  · rw [request,thinRatio]
    field_simp
    linarith only [lower_margin k,l]
  have z : cone (16/a)*a^3 ≤ 1000000000 := by
    linarith only [mul_le_mul_of_nonneg_right (cone_bound p l) p.le,l]
  rw [request,thinRatio]
  field_simp
  unfold margin
  linarith only [mul_le_mul_of_nonneg_left z k.le,k]

theorem request_motion (p : 0 < a) (l : a ≤ 1) (k : 0 < K) :
    1000000 ≤ a*request a K := by
  rw [request]
  field_simp
  linarith only [lower_margin k,pow_le_one₀ p.le l (n:=7),l]

theorem request_offsets (p : 0 < a) (l : a ≤ 1) (k : 0 < K) :
    201 ≤ allowance a * request a K := by
  rw [request,allowance]
  field_simp
  linarith only [lower_margin k,pow_le_one₀ p.le l (n:=4)]

theorem allow (p : 0 < a) (l : a ≤ 1) : allowance a ≤ a/10 := by
  unfold allowance
  linarith only [pow_le_of_le_one p.le l (by decide : (4:ℕ) ≠ 0),p]

theorem restrict (p : 0 < a) (l : a ≤ 1) (t₀ : 0 < θ) (m : 0 < S.d i)
    (b : E ≤ allowance a * θ*S.d i) : Restricted S a θ E i := by
  have q := cone_pos (div_pos (by norm_num : (0:ℝ) < 16) p)
  unfold Restricted
  unfold allowance at b
  linarith only [mul_le_mul_of_nonneg_left b q.le,mul_le_mul_of_nonneg_right (cone_bound p l)
    (mul_pos (pow_pos p 2) (mul_pos t₀ m)).le,mul_pos (pow_pos p 2) (mul_pos t₀ m)]

end
end Voronoi.Chords
