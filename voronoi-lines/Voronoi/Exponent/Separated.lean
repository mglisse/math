import Voronoi.Exponent.Planes
import Voronoi.Exponent.LocalSpeed

/-!
# Separated contacts at a common radial parameter

Using the full error ball in the tube avoids converting the
coordinates of the selected points in two different oblique bases.
The transverse gradient test uses only endpoints.
-/

namespace Voronoi.Exponent.Local

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s : Scale E} {f g h : Frame E} {Q R O X Y : E}
variable {K ε ε₁ η δ r t : ℝ} {I : Set ℝ}
variable {ι α β : Type*} {V : Finset ι} {P : ι → E} {x y : ι}
variable {A : α → Site E} {B : β → Site E} {a : ι → α} {b : ι → β}

structure Slice (g : Frame E) (O : E) (t η : ℝ) (X : E) : Prop where
  same : inner ℝ (X-O) g.T = t
  close : ‖X-O-t • g.T‖ ≤ η*t

theorem Slice.in_tube (p : Slice g O t η X) (f : Frame E)
    (ht : t ∈ I) (pt : 0 < t) (pk : 0 ≤ K) : InTube f O g.T K η I X := by
  let Z := t⁻¹ • (X-O-t • g.T)
  have size : ‖Z‖ ≤ η := by
    unfold Z
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pt)]
    exact (mul_le_mul_of_nonneg_left p.close (inv_pos.mpr pt).le).trans_eq
      (by field_simp)
  refine ⟨t,ht,g.T+Z,⟨0,Z,by simpa,size,by simp⟩,?_⟩
  rw [smul_add,show Z = t⁻¹ • _ from rfl,smul_smul,mul_inv_cancel₀ pt.ne',one_smul]
  abel

theorem Slice.size (p : Slice g O t η X) (pt : 0 < t) (tiny : η ≤ 1) :
    ‖X-O‖ ≤ 2*t := by
  have e := norm_le_norm_sub_add (X-O) (t • g.T)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos pt,g.normT,mul_one] at e
  linarith only [e,p.close,mul_le_of_le_one_left pt.le tiny]

theorem Slice.perp (p : Slice g O t η X) (q : Slice g O t η Y) :
    inner ℝ (Y-X) g.T = 0 := by
  have a := p.same
  have b := q.same
  rw [inner_sub_left] at a b ⊢
  linarith only [a,b]

theorem Slice.reference (p : Slice g O t η X) (pt : 0 < t) (tiny : η ≤ 1)
    {i : Site E} (h : ‖s.Q i O-Q‖ + K^2*(2*t) ≤ δ) (bound : ‖s.v i‖ ≤ K) :
    ‖s.Q i X-Q‖ ≤ δ := by
  have d := (gradient_change O (X-O) bound).trans
    (mul_le_mul_of_nonneg_left (p.size pt tiny) (sq_nonneg _))
  rw [add_sub_cancel] at d
  exact (norm_sub_le_norm_sub_add_norm_sub _ (s.Q i O) _).trans
    (by linarith only [h,d])

/-- Conditions for one side of the bipartite graph. The sign of f.e
can be chosen before making the comparison tests. -/
structure SeparatedSide (s : Scale E) (g f : Frame E) (O : E) (V : Finset ι)
    (P : ι → E) (A : α → Site E) (a : ι → α) (Q : E)
    (t K δ η ε ε₁ : ℝ) (I : Set ℝ) : Prop where
  pk : 0 ≤ K
  orth : inner ℝ f.e g.T = 0
  orient : 0 ≤ inner ℝ f.e g.e
  angle : 6*ε ≤ |inner ℝ g.N f.N|
  bound : ∀ i, ‖s.v (A i)‖ ≤ K
  reference : ∀ i, ‖s.Q (A i) O-Q‖ + K^2*(2*t) ≤ δ
  comparisons : ∀ i j, i ≠ j → Estimate s f O g.T (A i) (A j) K η ε ε₁ I
  wins : Comparisons.UniqueWins V a (fun i z => s.f (A i) (P z))

theorem SeparatedSide.side (h : SeparatedSide s g f O V P A a Q t K δ η ε ε₁ I)
    (pt : 0 < t) (tiny : η ≤ 1) (slice : ∀ z ∈ V, Slice g O t η (P z)) :
    Side s V P A a Q δ :=
  ⟨fun i _ hx => (slice _ hx).reference pt tiny (h.reference i) (h.bound i),h.wins⟩

theorem SeparatedSide.ordered (h : SeparatedSide s g f O V P A a Q t K δ η ε ε₁ I)
    (pt : 0 < t) (ht : t ∈ I) (slice : ∀ z ∈ V, Slice g O t η (P z))
    (near : ∀ x ∈ V, ∀ y ∈ V, |inner ℝ (P y-P x) g.N| ≤ ε*‖P y-P x‖) :
    Comparisons.Ordered V (fun z => inner ℝ (P z) g.e) (fun i z => s.f (A i) (P z)) := by
  have bound := h.angle.trans (transverse_margin h.orth)
  rw [abs_of_nonneg h.orient] at bound
  apply Local.ordered h.comparisons (fun x hx => (slice _ hx).in_tube _ ht pt h.pk)
  intro x hx y hy le
  apply oriented_secant (near _ hx _ hy) ((slice _ hx).perp (slice _ hy)) _ (by linarith)
  rwa [inner_sub_left,sub_nonneg]

/-- Every nonempty graph of such witnesses has a leaf, including on
any purported cycle. -/
theorem separated (left : SeparatedSide s g f O V P A a Q t K δ η ε ε₁ I)
    (right : SeparatedSide s g h O V P B b R t K δ η ε ε₁ I)
    (pt : 0 < t) (ht : t ∈ I) (tiny : η ≤ 1) (slice : ∀ z ∈ V, Slice g O t η (P z))
    (ties : ∀ z ∈ V, s.f (A (a z)) (P z) = s.f (B (b z)) (P z))
    (pr : 0 < r) (normal : Q-R = r • g.N) (small : 2*δ ≤ r*ε)
    (hv : V.Nonempty)
    (simple : ∀ x ∈ V, ∀ y ∈ V, a x = a y → b x = b y → x = y) :
    ∃ z ∈ V, (∀ x ∈ V, a x = a z → x = z) ∨ (∀ x ∈ V, b x = b z → x = z) := by
  have near (x : ι) (hx : x ∈ V) (y : ι) (hy : y ∈ V) :=
    near_plane (left.side pt tiny slice) (right.side pt tiny slice) ties
      pr normal small hx hy
  exact Comparisons.leaf hv simple
    (Comparisons.consecutive_of_ordered left.wins (left.ordered pt ht slice near))
    (Comparisons.consecutive_of_ordered right.wins (right.ordered pt ht slice near))

end Voronoi.Exponent.Local
