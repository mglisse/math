import Voronoi.PinnedRadii.Pass

/-!
# Comparing two edges within one star
-/

namespace Voronoi.PinnedRadii

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Bundle Chords Copies
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N T X Y U V W O : R3} {a d m r s c θ τ ε δ σ h t A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {f : ℕ → ℕ} {w : Finset S.label → ℝ}
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}
variable {D L : ℝ}
variable {I J : Fin n → Finset S.label} {g₀ : RayGrid}
variable {I₀ J₀ : Fin (steps n) → Finset S.label} {a₁ a₂ : Fin n}

/-- Only the observations on two edges with the same small line x
are compared here. The other endpoints may coincide. -/
structure Link (S : Sample R3 χ) (c B A K R : ℝ) (x y z : S.label)
    (I J : Fin n → Finset S.label) : Prop where
  left : Prepared S c B A K R x y I
  right : Prepared S c B A K R x z J
  gap : ∀ i j, i < j → R*S.d (I i) ≤ S.d (J j)
  back : ∀ i j, i < j → R*S.d (J i) ≤ S.d (I j)
  pin : ∀ i j, ‖S.Q (J j) x‖ ≤ S.d (I i)
  off : ∀ j, ‖(S.L y).p‖ ≤ S.d (J j)
  angle : ∀ i j, ShortPairs.angle S (I i) (J j) x ≤ 1
  near : ∀ i j, change S (J j) (I i) ≤ 1

theorem Link.pick (p : Link S c B A K R x y z I J) {r : Fin q → Fin n} (s : StrictMono r) :
    Link S c B A K R x y z (I ∘ r) (J ∘ r) :=
  ⟨p.left.take (fun _ _ h => h) s,p.right.take (fun _ _ h => h) s,
    fun _ _ h => p.gap _ _ (s h),fun _ _ h => p.back _ _ (s h),fun i j => p.pin (r i) (r j),
    fun j => p.off (r j),fun i j => p.angle (r i) (r j),fun i j => p.near (r i) (r j)⟩

namespace Boost
variable (b : Boost c B A K R D L)
include b

omit [Fintype β] in
theorem below (p : Link S c B A K R x y z I₀ J₀) {u : Bool}
    (l : Status S c B x y I₀ (some u)) (r : Status S c B x z J₀ (some u))
    (lock : Locked S name K (slope S)) (eq : name x y = name x z) (lt : a₁ < a₂) :
    L*S.r (I₀ (pos a₁)) ≤ S.r (J₀ (pos a₂)) := by
  obtain ⟨ll,lr⟩ := l
  obtain ⟨rl,rr⟩ := r
  have e := here (S:=S) x y
  have f := here (S:=S) x z
  have h := (more a₁).trans (between lt)
  have a : Mixed S c (I₀ (pos a₁)) x y := p.left.mixed e _
  have t := p.right.pair_lo rl f f (before a₂)
  have j := b.low t (p.right.far f _) (p.right.grow f f (before a₂))
  have d := b.le a.pd t.first.pd (p.gap _ _ h)
  suffices S.r (I₀ (pos a₁)) ≤ 64*S.r (J₀ (prev a₂)) by
    change 64*L*S.r (J₀ (prev a₂)) ≤ S.r (J₀ (pos a₂)) at j
    linarith only [mul_le_mul_of_nonneg_left this b.lt.le,j]
  by_contra! h₀
  have w := reversal a t.first (ll e e _).1 (rl f f _).1 (p.pin _ _) (p.angle _ _) d h₀.le
  cases u with
  | false =>
    have k := lock t.first.hit a.hit eq.symm ((p.right.low rl rr f (before a₂)).fits b.slope_fit)
    exact b.locked a.pd a.ps (p.gap _ _ h) k w
  | true =>
    change ∀ i j, i < j → _ at lr
    exact b.escape a.pd a.ps (p.gap _ _ (between lt)) t.first.turn (lr _ _ (more a₁)) w

omit [Fintype β] in
theorem above (p : Link S c B A K R x y z I₀ J₀)
    (l : Status S c B x y I₀ none) (r : Status S c B x z J₀ none)
    (lock : Locked S name K (volume S)) (eq : name x y = name x z)
    (ax : ‖axis S x z-axis S x y‖ ≤ 1/100) (lt : a₁ < a₂) :
    L*S.r (I₀ (pos a₁)) ≤ S.r (J₀ (pos a₂)) := by
  obtain ⟨ll,lr⟩ := l
  obtain ⟨rl,rr⟩ := r
  have e := here (S:=S) x y
  have f := here (S:=S) x z
  have a := p.left.high ll lr e (more a₁) (two a₁)
  have t := p.right.high rl rr f (more a₂) (two a₂)
  have s := p.right.pair_hi rl f ((before a₁).trans (increasing lt))
  have g := b.le s.first.pd a.start.first.pd (p.back _ _ (before a₁))
  have d := p.gap _ _ (increasing lt)
  have l := b.le a.start.first.pd t.start.first.pd d
  have h : High S c x z (I₀ (pos a₁)) :=
    (mul_le_mul_of_nonneg_left l (mul_pos (by norm_num : (0:ℝ) < 10000000000) s.first.ps).le).trans s.b
  have z := b.crossing a t lock eq s (p.near _ _) g ((p.right.off f f _).2.trans g)
    (p.off _) h ax (p.left.far e _) d
  change 64*L*S.r (I₀ (pos a₁)) ≤ S.r (J₀ (pos a₂)) at z
  have m : 0 < S.r (I₀ (pos a₁)) := S.positive_r _ a.start.first.mem
  linarith only [z,mul_pos b.lt m]

end Boost

end
end Voronoi.PinnedRadii
