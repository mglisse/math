import Voronoi.Chords.Rows

/-!
# Comparability at both ends of each lifted edge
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

def slopeFactor (c K : ℝ) := max (2*K) (20000/c)

def widthFactor (c B K : ℝ) := max (50000/c^2) (max 1 (10000000000000000000000000*K*B/c^7))

theorem slopeFactor_pos (p : 0 < c) (K : ℝ) : 0 < slopeFactor c K :=
  lt_of_lt_of_le (by positivity) (le_max_right _ _)

theorem widthFactor_pos (c B K : ℝ) : 0 < widthFactor c B K :=
  one_pos.trans_le ((le_max_left _ _).trans (le_max_right _ _))

variable {W₀ : Table S n} {t₁ t₂ t₃ t₄ : Fin n}

namespace Block
variable (p : Block S F W₀ c δ B A K R)
include p

omit [Fintype β] in
theorem slope_comp (h : Below S F W₀ c) (s : ShortLegs S c F W₀ (lowCap S W₀ B))
    (l : t₁ < t₂) (left : ∀ x y, π₀ (name x y) = x)
    (lock : Locked S name K (slope S)) :
    Comparable (S:=S) F name (slope S) (slopeFactor c K) := by
  intro x y u v e f g
  have pos := (p.mixed f t₁).ps
  rcases g with g|g
  · have eq := (left _ _).symm.trans ((congrArg π₀ g).trans (left _ _))
    subst u
    exact (lock (p.mixed e t₁).hit (p.mixed f t₁).hit g
      ((p.low h s e l).fits p.bound.slope_fit)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) pos.le)
  have eq := (left _ _).symm.trans ((congrArg π₀ g).trans (left _ _))
  subst v
  exact (p.pair_lo h f e l).gaps.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) pos.le)

theorem large_end (h : Above S F W₀ c) (e : F x y) (f : F u y) (l : t₁ < t₂)
    (near : ‖axis S x y-axis S u y‖ ≤ c^2/100000000) :
    width S x y ≤ widthFactor c B K * width S u y := by
  have z : width S x y ≤ 50000/c^2 * width S u y := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos p.bound.pc 2)]
    by_contra! a
    have d : Fork S c (W₀ t₂ u y) (W₀ t₁ x y) u y x :=
      ⟨p.mixed f _,p.mixed e _,p.cap p.capδ f e _ _,p.jump e f l,
        (p.off f e _).1,(p.off e f _).1,h f f _,h f e _,p.thin e _,
        (norm_sub_rev _ _).le.trans near,by linarith only [a]⟩
    exact d.impossible
  exact z.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (p.mixed f t₁).pw.le)

omit [Fintype β] in
theorem small_end (h : Above S F W₀ c) (s : ShortLegs S c F W₀ (highCap S B))
    (e : F x y) (f : F x v) (l : t₁ < t₂) (r : t₂ < t₃) (t : t₃ < t₄)
    (near : ‖axis S x y-axis S x v‖ ≤ c^2/100000000)
    (eq : name x y = name x v) (lock : Locked S name K (volume S)) :
    width S x y ≤ widthFactor c B K * width S x v := by
  have m := p.high h s f l r
  have w := p.high h s e r t
  rcases le_total (width S x y) (width S x v) with a|a
  · exact a.trans (le_mul_of_one_le_left m.start.first.pw.le
      ((le_max_left _ _).trans (le_max_right _ _)))
  have g : Shared S c (W₀ t₁ x v) (W₀ t₂ x y) x v y := by
    refine ⟨p.mixed f _,p.mixed e _,p.cap p.capδ f e _ _,
      ordered p.bound.pc p.bound.cap m.start.first.pd w.start.first.pd (p.jump f e l),
      (p.off f e _).2,(p.off e f _).2,h f f _,h f e _,?_,a⟩
    rw [norm_sub_rev]
    linarith only [near,m.start.first.unit_sq]
  have z := lock w.start.first.hit m.start.first.hit eq (w.fits p.bound.vol_fit)
  have lo := (w.bounds w.start.first.hit.right w.start.first.hit.ne).1.trans z
  have hi := (m.bounds m.start.first.hit.right m.start.first.hit.ne).2
  have u := lo.trans (mul_le_mul_of_nonneg_left hi (by have := p.bound.pk; positivity))
  have b : width S x y ≤ 10000000000000000000000000*K*B/c^7 * width S x v := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos p.bound.pc 7)]
    apply le_of_mul_le_mul_right _ w.start.first.ap
    linarith only [mul_le_mul_of_nonneg_left u (sq_nonneg c),
      mul_le_mul_of_nonneg_left g.aperture_bound
        (mul_pos (mul_pos p.bound.pk p.bound.pb) m.start.first.pw).le]
  exact b.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans
    (le_max_right _ _)) m.start.first.pw.le)

omit [Fintype β] in
theorem width_comp (h : Above S F W₀ c) (s : ShortLegs S c F W₀ (highCap S B))
    (l : t₁ < t₂) (r : t₂ < t₃) (t : t₃ < t₄)
    (near : Together (S:=S) F (axis S) (c^2/100000000))
    (left : ∀ x y, π₀ (name x y) = x) (lock : Locked S name K (volume S)) :
    Comparable (S:=S) F name (width S) (widthFactor c B K) := by
  intro x y u v e f g
  have z := near e f
  rw [dist_eq_norm] at z
  rcases g with g|g
  · have eq := (left _ _).symm.trans ((congrArg π₀ g).trans (left _ _))
    subst u
    exact p.small_end h s e f l r t z g lock
  have eq := (left _ _).symm.trans ((congrArg π₀ g).trans (left _ _))
  subst v
  exact p.large_end h e f l z

end Block

end
end Voronoi.Chords
