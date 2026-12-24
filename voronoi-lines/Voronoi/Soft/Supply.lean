import Voronoi.Soft.Lever

/-!
# A test at the upper end of a path under a common spatial bound
-/

namespace Voronoi.Soft

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths Copies SpatialTree
open ShortPairs
variable {w : Finset S.label → ℝ}

theorem covers (p : Setup S a t K) (m : Chords.Mixed S c i x y) (pb : 0 < B) (big : 17*B ≤ M) :
    B*Chords.slope S x y*S.d i ≤ M*(a i*S.d i) ∧ B*Chords.width S x y ≤ M*(a i*S.d i) := by
  have pa := p.pa _ m.hit.mem
  have z := mul_le_mul_of_nonneg_right big (mul_pos pa m.pd).le
  have h : ‖S.Q i x‖ ≤ S.d i := by linarith only [tiny m,m.pd]
  have g : Chords.slope S x y ≤ 8*a i := p.tilt i m.hit.mem y m.hit.right x m.hit.left
  constructor
  · linarith only [z,mul_le_mul_of_nonneg_right g (mul_pos pb m.pd).le,
      mul_pos pb (mul_pos pa m.pd)]
  linarith only [z,mul_le_mul_of_nonneg_left (origin_width p m.hit h) pb.le]

namespace Lever
variable (b : Lever S a K M s H i x u)
include b

theorem across (p : Chords.Mixed S c i x y) (q : Chords.Mixed S c j x y)
    (d : ‖S.Q i x-S.Q j x‖ ≤ s) : Chords.Across S i j (axis S i x u) H := by
  have x₀ : 2*size S i x u / S.r j ≤ 4*(H/‖S.X j‖) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (S.positive_r _ q.hit.mem) q.length]
    linarith only [mul_le_mul_of_nonneg_right b.cover q.length.le,
      mul_le_mul_of_nonneg_left (center q) b.posH.le]
  have z := b.cross q.hit.mem q.hit.left b.room d
  change _ ≤ _ + error S i x u s + _ at z
  have e := b.err p
  rw [mul_div_assoc] at e
  unfold Chords.Across
  rw [add_div]
  linarith only [x₀,z,e,(abs_le.mp (dot_change q b.unit)).2,angle_change p q,p.ap,q.ap,
    div_pos p.ma b.posH,div_pos q.ma b.posH,div_pos b.posH q.length,
    show 0 ≤ Chords.change S i j from norm_nonneg _]

theorem high (p : Setup S a t K) (m : Chords.Mixed S c i x y) (pb : 0 < B) (big : 17*B ≤ M) :
    B*Chords.slope S x y*S.d i ≤ H ∧ B*Chords.width S x y ≤ H := by
  rw [b.scale]
  exact covers p m pb big

theorem ready (p : Setup S a t K) (pb : 0 < B) (big : 17*B ≤ M)
    (long : 5*c*S.d i ≤ dist (S.Q i x) (S.Q i y)) (near : ‖S.Q i x‖ ≤ T) (small : 2*T ≤ s) :
    Chords.ReadyAt S c B (fun _ => T) i x y := by
  refine ⟨long,near,?_⟩
  intro n I m h k
  refine .inr (.inl ⟨_,_,b.arm m,fun j => b.across m (h j) ?_,b.high p m pb big⟩)
  linarith only [near,k j,small,norm_sub_le (S.Q i x) (S.Q (I j) x)]

end Lever

end
end Voronoi.Soft
