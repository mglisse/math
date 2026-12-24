import Voronoi.Tilted.Location
import Voronoi.Opposite.Margin

/-!
# Keeping the two radii separate in the turn estimate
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

def Low (S : Sample R3 χ) (ρ : ℝ) (i : Finset S.label) := 10^4*ρ < S.d i

namespace Located
variable (p : Data S a t) (l : Located S t O ρ i) (q : Located S t O ρ j)
include l q

theorem shift (h : Low S ρ i) (u : End S i x) (v : End S j x) :
    2*‖S.Q i x-S.Q j x‖ ≤ S.d i := by
  rw [← dist_eq_norm]
  unfold Low at h
  linarith only [h,l.close u,q.close v,l.pos,dist_triangle_left (S.Q i x) (S.Q j x) O]

include p

theorem probe (h : Low S ρ i) (e : S.Hit i x u) (w : ShortAt S i x u) (g : End S j x) :
    S.r i*S.r j*Chords.slope S x u*angle S i j x ≤
      64*(S.r j*length S i x u+S.r i*S.d i) := by
  have v := g.choose_spec.1.left
  refine Opposite.turn e q.mem v ((p.aligned e).trans (by norm_num)) (p.cap l.mem q.mem e.left v)
    (S.positive_d _ l.mem) ?_ ?_
  · rw [← dist_eq_norm]
    unfold Low at h
    linarith only [h,l.close ⟨_,e.symm,swap w⟩,q.close g,l.pos,
      dist_triangle_left (S.Q i u) (S.Q j x) O]
  have z := p.tiny e w
  rw [p.slope e] at z
  have s := p.gap_pos e w
  linarith only [z,show ‖side S i x u‖ ≤ width S i x u from le_max_left ..,
    norm_nonneg (side S i x u),mul_le_mul_of_nonneg_right (p.aligned e)
      (mul_pos s (S.positive_d _ l.mem)).le,mul_pos s (S.positive_d _ l.mem)]

omit p in
theorem separation (h : Low S ρ i) (e : S.Hit i x u) (w : ShortAt S i x u) (g : End S j x)
    (far : 64*S.r i ≤ S.r j) : S.d i ≤ 16*S.r i*angle S i j x := by
  obtain ⟨z,m,d⟩ := Travel.distant l.mem x
  have v := l.shift q h ⟨_,e,w⟩ g
  have b := ShortPairs.lower l.mem q.mem e.left g.choose_spec.1.left m
    (by linarith only [v,d]) far
  have side₀ : ‖side S i x z‖ ≤ S.d i := (side_le _ _ _ _).trans (Aspect.span l.mem e.left m)
  have f := mul_le_mul_of_nonneg_right side₀ (mul_nonneg (S.positive_r _ l.mem).le
    (show 0 ≤ ShortPairs.angle S i j x from norm_nonneg _))
  apply le_of_mul_le_mul_left _ (S.positive_d _ l.mem)
  rw [← ShortPairs.angle] at b
  linarith only [b,f,pow_le_pow_left₀ (S.positive_d _ l.mem).le d 2]

theorem radius (h : Low S ρ i) (e : S.Hit i x u) (w : ShortAt S i x u) (g : End S j x) :
    Chords.slope S x u*S.r j ≤ 2000*S.r i := by
  rcases le_total (64*S.r i) (S.r j) with far|far
  · have f := mul_le_mul_of_nonneg_right (l.separation q h e w g far)
      (mul_pos (p.gap_pos e w) (S.positive_r _ q.mem)).le
    apply le_of_mul_le_mul_right _ (S.positive_d _ l.mem)
    linarith only [f,l.probe p q h e w g,
      mul_le_mul_of_nonneg_left (p.small e w) (S.positive_r _ q.mem).le,
      mul_pos (S.positive_r _ l.mem) (S.positive_d _ l.mem)]
  linarith only [mul_le_mul_of_nonneg_right (p.aligned e) (S.positive_r _ q.mem).le,
    far,S.positive_r _ l.mem]

theorem turn (h : Low S ρ i) (e : S.Hit i x u) (w : ShortAt S i x u) (g : End S j x) :
    Chords.slope S x u*S.r j*angle S i j x ≤ 128*S.d i := by
  have z : S.r j*length S i x u ≤ S.r i*S.d i := by
    apply le_of_mul_le_mul_left _ (p.gap_pos e w)
    linarith only [mul_le_mul_of_nonneg_right (l.radius p q h e w g) (length_pos e).le,
      mul_le_mul_of_nonneg_left (p.small e w) (S.positive_r _ l.mem).le,
      mul_pos (S.positive_r _ l.mem) (length_pos e)]
  apply le_of_mul_le_mul_left _ (S.positive_r _ l.mem)
  linarith only [l.probe p q h e w g,z]

end Located

end
end Voronoi.Tilted
