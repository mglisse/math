import Voronoi.Chords.Directions

/-!
# Variation on one edge in the offset regime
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

namespace Mixed
variable (p : Mixed S c i x y) (t₀ : Mixed S c j x y)
include p

theorem slow (hi : High S c x y i) :
    10000000000*slope S x y * speed S i x y ≤ c^2*aperture S i := by
  apply le_of_mul_le_mul_left _ p.pw
  rw [mul_left_comm,p.rate,mass]
  unfold High at hi
  linarith only [mul_le_mul_of_nonneg_right hi p.ap.le]

include t₀
theorem high_change (l : change S i j ≤ 1) (a : High S c x y i) :
    change S i j ≤ 1000000*(speed S i x y + speed S j x y) := by
  have v := across (by norm_num : (0:ℝ) < 1/2) (S.L x).unit p.axis_unit
    (by linarith only [p.normal a (mem_insert_self _ _)]) _ _ p.unit t₀.unit l
  change change S i j ≤ _*(aim S i x + _ + aim S j x + _) at v
  linarith only [v,p.dot_upper,t₀.dot_upper,p.size_speed,t₀.size_speed,p.fast,t₀.fast,
    p.projection p.hit.left,t₀.projection t₀.hit.left]

theorem same_aperture (l : change S i j ≤ 1) (a : High S c x y i) (b : High S c x y j) :
    c*aperture S i ≤ 500*aperture S j := by
  have v : 2*c*aperture S i ≤ 402*aperture S j + slope S x y * change S i j :=
    p.diff_upper t₀.toVisit
  have u := mul_le_mul_of_nonneg_left (p.high_change t₀ l a) p.ps.le
  have h : c^2 ≤ c := by simpa [sq] using mul_le_of_le_one_left p.pc.le p.cap
  linarith only [u,v,p.slow a,t₀.slow b,mul_le_mul_of_nonneg_right h p.ap.le,
    mul_le_mul_of_nonneg_right p.unit_sq t₀.ap.le,t₀.ap,mul_pos p.pc p.ap]

end Mixed

structure HighPair (S : Sample R3 χ) (c : ℝ) (i j : Finset S.label) (x y : S.label) : Prop where
  first : Mixed S c i x y
  last : Mixed S c j x y
  cap : change S i j ≤ 1
  jump : Jump c (S.d i) (S.d j)
  a : High S c x y i
  b : High S c x y j

namespace HighPair
variable (p : HighPair S c i j x y)
include p

theorem early : c*aperture S i ≤ 500*aperture S j :=
  p.first.same_aperture p.last p.cap p.a p.b

theorem late : c*aperture S j ≤ 500*aperture S i :=
  p.last.same_aperture p.first ((change_symm _ _ _).le.trans p.cap) p.b p.a

theorem grow : 1000000 * mass S i ≤ c^2*mass S j := by
  have z : 1000000000*S.d i ≤ c^3*S.d j := p.jump
  apply le_of_mul_le_mul_left _ p.first.pc
  unfold mass
  linarith only [mul_le_mul_of_nonneg_right z p.last.ap.le,
    mul_le_mul_of_nonneg_left p.early p.first.pd.le,
    mul_pos p.first.pc (mul_pos p.first.pd p.first.ap)]

theorem increasing : mass S i ≤ mass S j := by
  linarith only [p.grow,mul_le_mul_of_nonneg_right p.first.unit_sq p.last.ma.le,p.first.ma]

theorem turns :
    c^2*mass S j ≤ width S x y * change S i j ∧
    width S x y * change S i j ≤ 2000000*mass S j := by
  constructor
  · have d := dip S j i x y
    rw [change_symm] at d
    unfold spanVec at d
    linarith only [p.grow,d,p.first.offset_le,p.last.offset_pos,p.first.ma]
  have z := mul_le_mul_of_nonneg_left (p.first.high_change p.last p.cap p.a) p.first.pw.le
  rw [mul_left_comm _ (1000000:ℝ),mul_add,p.first.rate,p.last.rate] at z
  linarith only [p.increasing,z]

end HighPair

end
end Voronoi.Chords
