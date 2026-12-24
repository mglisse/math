import Voronoi.Soft.Cross

/-!
# A bound on the turn at a shared line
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

def error (S : Sample R3 χ) (i : Finset S.label) (x u : S.label) (s : ℝ) :=
  s*rate S i x u / size S i x u

namespace Chord
variable (b : Chord S a K i x u)
include b

theorem floor (ps : 0 ≤ s) : s/S.r i ≤ error S i x u s := by
  rw [error,div_le_div_iff₀ b.pr b.wide,mul_assoc,mul_comm (rate S i x u),rate_mul b.hit]
  exact mul_le_mul_of_nonneg_left (size_le _ _ _ _) ps

theorem on (l : ShortPairs.length S i x u ≤ s) :
    |inner ℝ (axis S i x u) (normal S i x)| ≤ error S i x u s :=
  b.own.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right l (rate_pos b.hit).le) b.wide.le)

theorem other (c : Chord S a K j x v)
    (l : ShortPairs.length S i x u ≤ s) (h : 10000*K*s ≤ S.d i)
    (d : ‖S.Q i x-S.Q j x‖ ≤ s) :
    inner ℝ (axis S i x u) (normal S j x) ≤ 2*error S j x v s +
      error S i x u s + angle S i j x/10000 := by
  have g : 2*size S i x u / S.r j ≤ 2*error S j x v s := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right ((size_le _ _ _ _).trans l) c.pr.le).trans
        (c.floor (b.pos.le.trans l))) (by norm_num)
  exact (b.cross c.hit.mem c.hit.left h d).trans (add_le_add (add_le_add g le_rfl) le_rfl)

end Chord

/-- All short chords and the displacement of the shared contact
are small compared with both diameters. -/
structure Meet (S : Sample R3 χ) (a : Finset S.label → ℝ) (K s : ℝ)
    (i j : Finset S.label) (x u v : S.label) : Prop where
  left : Chord S a K i x u
  right : Chord S a K j x v
  small : ShortPairs.length S i x u ≤ s
  later : ShortPairs.length S j x v ≤ s
  shift : ‖S.Q i x-S.Q j x‖ ≤ s
  first : 100000000*K*s ≤ S.d i
  last : 100000000*K*s ≤ S.d j
  cap : ‖normal S i x-normal S j x‖ ≤ 1
  near : ‖axis S i x u-axis S j x v‖ ≤ 1/100

namespace Meet
variable (p : Meet S a K s i j x u v)
include p

theorem ps : 0 < s := p.left.pos.trans_le p.small

theorem symm : Meet S a K s j i x v u :=
  ⟨p.right,p.left,p.later,p.small,by rw [norm_sub_rev]; exact p.shift,p.last,p.first,
    by rw [norm_sub_rev]; exact p.cap,by rw [norm_sub_rev]; exact p.near⟩

theorem bound : 10000*K*s ≤ S.d i := by
  linarith only [p.first,mul_pos p.left.pk p.ps]

theorem test : inner ℝ (axis S i x u) (normal S j x) ≤ 2*error S j x v s +
    error S i x u s + angle S i j x/10000 := p.left.other p.right p.small p.bound p.shift

theorem turn :
    angle S i j x ≤ 200*(error S i x u s+error S j x v s) := by
  have l := p.left.on p.small
  have r := p.right.on p.later
  have a := (abs_nonneg _).trans l
  have b := (abs_nonneg _).trans r
  have c : 0 ≤ angle S i j x := norm_nonneg _
  have g := p.symm.test
  rw [ShortPairs.angle,norm_sub_rev (normal S j x),← ShortPairs.angle] at g
  have v := Chords.screen_pos (norm_normal p.left.hit.mem p.left.hit.left)
    (norm_normal p.right.hit.mem p.right.hit.left) p.cap (S.L x).unit p.left.unit p.left.perp
    p.near p.test g (by positivity) (by positivity)
  rw [normal_orth,normal_orth,abs_zero,← ShortPairs.angle] at v
  linarith only [l,r,v,a,b]

end Meet

end
end Voronoi.Soft
