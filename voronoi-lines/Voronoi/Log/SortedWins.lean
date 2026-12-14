import Voronoi.Log.FixedClose

/-!
# A common slope coordinate orders the wins on one side
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
open Set Nearest Local
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E} {G : TestGraph S q} {K ξ r κ : ℝ} {D : ℕ}
variable {s : Scale E} {O T P U Q R B : E} {f g h : Frame E} {δ γ σ η ε u b d μ : ℝ}
variable {A : Annuli n κ} {a : ℕ → ℝ} {C : TestGraph S q → Prop}

namespace OrderedWins

variable {i j : Site E} {I : Set ℝ} {v X Y Z : E} {t ε₁ l : ℝ}

theorem strictly_positive (bound : ‖Z - l • f.e‖ ≤ ε*|l|)
    (trans : ε*‖v‖ < inner ℝ f.e v) (pl : 0 < l) : 0 < inner ℝ Z v := by
  have e := (abs_real_inner_le_norm (Z-l • f.e) v).trans
    (mul_le_mul_of_nonneg_right bound (norm_nonneg _))
  rw [inner_sub_left,real_inner_smul_left,abs_of_pos pl] at e
  linarith only [(abs_le.mp e).1,mul_lt_mul_of_pos_left trans pl]

/-- At the center of the test the full gradient difference is observed
in one common direction. In particular v need not be the frame vector
chosen separately for this pair of labels. -/
theorem order (h : Estimate s f O T i j K η ε ε₁ I) (atX : InTube f O T K η I X)
    (atY : InTube f O T K η I Y) (k : 0 ≤ K) (w : 0 ≤ η) (center : t ∈ I)
    (trans : ε*‖v‖ < inner ℝ f.e v)
    (cmp : inner ℝ (s.Q i (O+t • T)) v ≤ inner ℝ (s.Q j (O+t • T)) v)
    (left : s.f j X < s.f i X) (right : s.f i Y < s.f j Y)
    (back : ε*‖X-Y‖ ≤ inner ℝ f.e (X-Y)) : False := by
  obtain ⟨u,h⟩ := h
  obtain ⟨a,pos,_,cone⟩ := h t center
  have neg : u < 0 := by
    rcases mul_pos_iff.mp pos with ⟨p,_⟩|⟨_,q⟩
    · have h := strictly_positive (cone T (tube_center _ _ k w)) trans p
      rw [inner_sub_left] at h
      exact (cmp.not_gt (sub_pos.mp h)).elim
    · exact q
  have atPoint {Z : E} (g : InTube f O T K η I Z) :
      inner ℝ (s.Q i Z-s.Q j Z) (X-Y) ≤ 0 := by
    obtain ⟨r,hr,W,tube,eq⟩ := g
    obtain ⟨l,p,_,c⟩ := h r hr
    rw [eq]
    exact cone_dot_neg (c W tube) back
      (le_of_not_gt fun a => p.not_ge (mul_nonpos_of_nonneg_of_nonpos a.le neg.le))
  have eq : 2*((s.f i X-s.f j X)-(s.f i Y-s.f j Y)) =
      inner ℝ (s.Q i X-s.Q j X) (X-Y) + inner ℝ (s.Q i Y-s.Q j Y) (X-Y) := by
    simpa only [add_sub_cancel] using secant s i j Y (X-Y)
  linarith only [atPoint atX,atPoint atY,eq,left,right]

theorem separated (φ : Site E → Site E) {P : G.edge → E}
    (left : SeparatedSide s g f O G.edges P (φ ∘ G.A) G.l Q t K d η ε ε₁ I)
    (right : SeparatedSide s g h O G.edges P (φ ∘ G.B) G.m R t K d η ε ε₁ I)
    (pt : 0 < t) (ht : t ∈ I) (pe : 0 < ε) (pη : 0 ≤ η) (tiny : η ≤ 1)
    (slice : ∀ z ∈ G.edges, Slice g O t η (P z))
    (ties : ∀ z ∈ G.edges, s.f (φ (G.A (G.l z))) (P z) = s.f (φ (G.B (G.m z))) (P z))
    (pr : 0 < r) (normal : Q-R = r • g.N) (small : 2*d ≤ r*ε)
    (w : Display (Has G))
    (mid : w.Bracket (slope s g O g.T t ∘ φ ∘ S.L) (slope s g O g.T t ∘ φ ∘ S.L)) : False := by
  have near (x) (hx : x ∈ G.edges) (y) (hy : y ∈ G.edges) :=
    near_plane (left.side pt tiny slice) (right.side pt tiny slice) ties
      pr normal small hx hy
  have stay := Comparisons.consecutive_of_ordered right.wins (right.ordered pt ht slice near)
  refine w.far (slope s g O g.T t ∘ φ ∘ S.L) _ ?_ stay mid.1 mid.2.1
  intro a b ne cmp
  have diff : G.l a ≠ G.l b := fun e => ne (congrArg G.i e)
  have bound := left.angle.trans (transverse_margin left.orth)
  rw [abs_of_nonneg left.orient] at bound
  have margin : ε*‖g.e‖ < inner ℝ f.e g.e := by rw [g.norme]; linarith only [bound,pe]
  by_contra! rev
  refine order (left.comparisons _ _ diff) ((slice a (mem_univ _)).in_tube _ ht pt left.pk)
    ((slice b (mem_univ _)).in_tube _ ht pt left.pk) left.pk pη ht margin cmp
    (left.wins a (mem_univ _) _ diff) (left.wins b (mem_univ _) _ diff.symm) ?_
  apply oriented_secant (near b (mem_univ _) a (mem_univ _))
    ((slice b (mem_univ _)).perp (slice a (mem_univ _))) _ (by linarith only [bound])
  rw [inner_sub_left]
  exact sub_nonneg.mpr rev.le

end OrderedWins

end Voronoi.Log
