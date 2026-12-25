import Voronoi.PinnedRadii.Growth

/-!
# Two ways to compare apertures in the offset dominated case
-/

namespace Voronoi.PinnedRadii

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Bundle Chords Copies
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N T X Y U V W O : R3} {a d m r s c θ τ ε δ σ h t A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}
variable {D L : ℝ}

namespace Boost
variable (b : Boost c B A K R D L)
include b

variable {i' j' k' : Finset S.label}

omit [Fintype β] in
theorem by_volume (p : HighRow S c B A i j k x y) (q : HighRow S c B A i' j' k' x z)
    (l : width S x y ≤ width S x z) (v : Locked S name K (volume S))
    (eq : name x y = name x z) : aperture S i' ≤ D*aperture S i := by
  have a := p.start.first
  have t := q.start.first
  have u := v t.hit a.hit eq.symm (q.fits b.vol_fit)
  have f := (q.bounds t.hit.right t.hit.ne).1.trans u
  have g := f.trans (mul_le_mul_of_nonneg_left (p.bounds a.hit.right a.hit.ne).2
    (mul_pos (by norm_num) b.pk).le)
  apply le_of_mul_le_mul_left _ (mul_pos (pow_pos b.pc 5) a.pw)
  linarith only [g,mul_le_mul_of_nonneg_left l (mul_pos (pow_pos b.pc 5) t.ap).le,
    mul_le_mul_of_nonneg_right b.vol (mul_pos a.pw a.ap).le]

theorem by_axis (p : Shared S c k i x z y) (q : HighPair S c k j x z) :
    aperture S j ≤ D*aperture S i := by
  apply le_of_mul_le_mul_left _ (pow_pos b.pc 3)
  linarith only [p.aperture_bound,mul_le_mul_of_nonneg_left q.late (sq_nonneg c),
    mul_le_mul_of_nonneg_right b.factor p.later.ap.le,p.later.ap]

omit [Fintype β] in
theorem crossing (p : HighRow S c B A i j k x y) (q : HighRow S c B A i' j' k' x z)
    (v : Locked S name K (volume S)) (eq : name x y = name x z)
    (r : HighPair S c l i' x z) (near : change S l i ≤ 1) (g : S.d l ≤ S.d i)
    (u : ‖(S.L z).p‖ ≤ S.d i) (w : ‖(S.L y).p‖ ≤ S.d l)
    (hi : High S c x z i) (ax : ‖axis S x z-axis S x y‖ ≤ 1/100)
    (f : 201*S.d i < S.r i) (jump : R*S.d i ≤ S.d i') :
    64*L*S.r i ≤ S.r i' := by
  apply b.grow p.start.first q.start.first f jump
  rcases le_total (width S x y) (width S x z) with h|h
  · exact b.by_volume p q h v eq
  exact b.by_axis ⟨r.first,p.start.first,near,g,u,w,r.a,hi,ax,h⟩ r

end Boost

end
end Voronoi.PinnedRadii
