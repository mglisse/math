import Voronoi.ShortPairs.Origin

/-!
# A change of scale for a near partner in the long-chord test
-/

namespace Voronoi.ShortPairs

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths

structure Factor (K B M η : ℝ) : Prop where
  pk : 1 ≤ K
  pb : 0 < B
  pm : 100*K ≤ M
  enough : 100*B*K ≤ M
  pos : 0 < η
  small : 10*M*η ≤ 1

namespace Factor

variable (b : Factor K B M η)
include b

theorem big : 1 ≤ M := by linarith only [b.pk,b.pm]

theorem positive : 0 < M := one_pos.trans_le b.big

theorem tiny : η ≤ 1 := by
  linarith only [b.small,mul_le_mul_of_nonneg_right b.big b.pos.le,b.pos]

theorem tiny_sq : 10*M*η^2 ≤ 1 := by
  rw [sq,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right b.small b.pos.le).trans (by simpa using b.tiny)

theorem fit (p : Setup S a t K) (e : S.Hit i x u)
    (tiny : ‖S.Q i x‖ ≤ η*S.d i) (wide : a i*S.d i ≤ K*‖side S i u x‖) :
    a i*S.d i ≤ 2*K*Chords.arm S x u := by
  have v := p.pa i e.mem
  have d := S.positive_d i e.mem
  have pk := one_pos.trans_le b.pk
  have z : 16*K*η ≤ 1 := by
    linarith only [b.small,mul_le_mul_of_nonneg_right b.pm b.pos.le,mul_pos pk b.pos]
  have s : Chords.slope S x u ≤ 8*a i := p.tilt i e.mem u e.right x e.left
  have err := mul_le_mul s tiny (norm_nonneg _) (by positivity)
  have g : ‖side S i u x‖ ≤ Chords.arm S x u + (8*a i)*(η*S.d i) := by
    linarith only [(abs_le.mp (arm_shift S i x u)).1,err]
  linarith only [wide,mul_le_mul_of_nonneg_left g pk.le,
    mul_le_mul_of_nonneg_right z (mul_pos v d).le]

theorem high (p : Setup S a t K) (e : S.Hit i x u) (f : S.Hit i x y)
    (tiny : ‖S.Q i x‖ ≤ η*S.d i) (wide : a i*S.d i ≤ K*‖side S i u x‖) :
    B*Chords.slope S x y*S.d i ≤ M*Chords.arm S x u ∧
    B*Chords.width S x y ≤ M*Chords.arm S x u := by
  have fit := b.fit p e tiny wide
  have d := S.positive_d i e.mem
  have k : 0 < K := one_pos.trans_le b.pk
  have z : 17*B*(a i*S.d i) ≤ M*Chords.arm S x u := by
    have pb := b.pb
    have u₀ : 0 < Chords.arm S x u :=
      pos_of_mul_pos_right ((mul_pos (p.pa i e.mem) d).trans_le fit) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left fit pb.le,mul_le_mul_of_nonneg_right b.enough u₀.le,
      mul_pos (mul_pos pb k) u₀]
  have h : ‖S.Q i x‖ ≤ S.d i := tiny.trans (mul_le_of_le_one_left d.le b.tiny)
  have s : Chords.slope S x y ≤ 8*a i := p.tilt i e.mem y f.right x e.left
  constructor
  · linarith only [z,mul_le_mul_of_nonneg_right s (mul_pos b.pb d).le,
      mul_pos b.pb (mul_pos (p.pa i e.mem) d)]
  linarith only [z,mul_le_mul_of_nonneg_left (origin_width p f h) b.pb.le]

end Factor

end
end Voronoi.ShortPairs
