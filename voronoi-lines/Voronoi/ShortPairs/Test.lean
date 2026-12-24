import Voronoi.ShortPairs.Factor
import Voronoi.Chords.Geometry

/-!
# A second short contact supplies the test for the distant winner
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

namespace Factor

variable (b : Factor K B M η)
include b

theorem arm_test (m : Chords.Mixed S c i x y) (e : S.Hit i x u)
    (tiny : ‖S.Q i x‖ ≤ η*S.d i) (short : length S i x u ≤ η*S.d i)
    (turn : Chords.slope S x u ≤ 1/2) (pos : 0 < Chords.arm S x u) :
    Chords.ArmTest S i x (Chords.ray S x u) (M*Chords.arm S x u) := by
  have q : ‖S.Q i u‖ ≤ 2*η*S.d i := by
    unfold length at short
    linarith only [tiny,short,norm_le_norm_sub_add (S.Q i u) (S.Q i x)]
  have l : ‖S.Q i x‖ ≤ 2*η*S.d i := by linarith only [tiny,norm_nonneg (S.Q i x)]
  refine ⟨mul_pos b.positive pos,?_,Chords.ray_unit _ pos,
    by linarith only [Chords.ray_perp S pos,turn],
    m.ray_at_scaled e.right pos b.positive l q ?_⟩
  · have g : Chords.arm S x u ≤ 4*η*S.d i := by
      linarith only [Chords.arm_fits S x u,((S.L x).sizes _).1.trans tiny,
        ((S.L u).sizes _).1.trans q]
    linarith only [mul_le_mul_of_nonneg_left g b.positive.le,
      mul_le_mul_of_nonneg_right b.small m.pd.le,m.pd]
  linarith only [mul_le_mul_of_nonneg_right b.tiny_sq (sq_nonneg (S.d i)),sq_nonneg (S.d i)]

theorem other (m : Chords.Mixed S c j x y) (ne : 0 < Chords.arm S x u) (tiny : ‖S.Q j x‖ ≤ η*S.d j) :
    Chords.AtView S j (Chords.ray S x u) (M*Chords.arm S x u) := by
  apply m.ray_other_scaled ne b.big
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) tiny 2)
    b.positive.le,mul_le_mul_of_nonneg_right b.tiny_sq (sq_nonneg (S.d j)),sq_nonneg (S.d j)]

theorem ready (p : Setup S a t K) (g : Chords.Limits c δ B S)
    (r : Chords.Room c δ B A J R) (e : S.Hit i x u) (f : S.Hit i x y)
    (long : 5*c*S.d i ≤ dist (S.Q i x) (S.Q i y)) (tiny : ‖S.Q i x‖ ≤ η*S.d i)
    (short : length S i x u ≤ η*S.d i) (wide : a i*S.d i ≤ K*‖side S i u x‖) :
    Chords.Ready S c B η i x y := by
  have turn : Chords.slope S x u ≤ 1/2 := by
    linarith only [g.narrow e,mul_le_mul_of_nonneg_right r.capδ r.pc.le,r.cap]
  refine ⟨long,tiny,?_⟩
  intro n I m h k
  have pos : 0 < Chords.arm S x u :=
    pos_of_mul_pos_right ((mul_pos (p.pa i e.mem) (S.positive_d i e.mem)).trans_le
      (b.fit p e tiny wide)) (mul_nonneg (by norm_num) (one_pos.trans_le b.pk).le)
  exact .inr (.inl ⟨_,_,b.arm_test m e tiny short turn pos,fun j =>
    (b.other (h j) pos (k j)).across m.toPose (h j).toPose (mul_pos b.positive pos),
    b.high p e f tiny wide⟩)

end Factor

end
end Voronoi.ShortPairs
