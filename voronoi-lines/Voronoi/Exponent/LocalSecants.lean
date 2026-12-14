import Voronoi.Exponent.LocalWitness
import Voronoi.Exponent.Comparisons

/-!
# Monotonicity using only endpoints of secants

This serves the separated test in §5 and the comparisons on Lipschitz
height graphs in §8.4. The graph need not be differentiable. Even the
two radial parameters and the scales of the two gradients may differ.
-/

namespace Voronoi.Exponent

open Set

variable {ι α : Type*}

namespace Comparisons

/-- Monotonicity of one comparison in one of the two directions.
The comparison need only have the correct sign where either label wins. -/
def OneWay (V : Finset ι) (t F : ι → ℝ) : Prop :=
  (∀ x ∈ V, ∀ y ∈ V, t x ≤ t y → F x ≤ F y) ∨
  (∀ x ∈ V, ∀ y ∈ V, t x ≤ t y → F y ≤ F x)

theorem one_way_consecutive {V : Finset ι} {t : ι → ℝ} {a : ι → α}
    (pairs : ∀ i j, i ≠ j → ∃ F, OneWay V t F ∧
      (∀ x ∈ V, a x = i → 0 < F x) ∧ (∀ x ∈ V, a x = j → F x < 0)) :
    Consecutive V t a := by
  intro x hx y hy z hz xy yz same
  by_contra diff
  obtain ⟨F,order,left,right⟩ := pairs _ _ diff
  rcases order with up|down
  · exact (right y hy rfl).not_ge ((left x hx rfl).le.trans (up _ hx _ hy xy))
  · exact (right y hy rfl).not_ge ((left z hz same.symm).le.trans (down _ hy _ hz yz))

end Comparisons

namespace Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s : Scale E} {f : Frame E} {O T U X Y Z : E} {i j : Site E}
variable {K ε ε₁ η l u : ℝ} {I : Set ℝ}

/-- The point can have a bounded normal shift and a small remaining
error relative to the radial coordinate. -/
def InTube (f : Frame E) (O T : E) (K η : ℝ) (I : Set ℝ) (X : E) : Prop :=
  ∃ t ∈ I, ∃ Z, Tube f.N T K η Z ∧ X = O+t • Z

theorem cone_dot (bound : ‖U - l • f.e‖ ≤ ε*|l|)
    (trans : ε*‖Z‖ ≤ inner ℝ f.e Z) (pl : 0 ≤ l) : 0 ≤ inner ℝ U Z := by
  have e := (abs_real_inner_le_norm (U-l • f.e) Z).trans
    (mul_le_mul_of_nonneg_right bound (norm_nonneg _))
  rw [inner_sub_left,real_inner_smul_left,abs_of_nonneg pl] at e
  linarith only [(abs_le.mp e).1,mul_le_mul_of_nonneg_left trans pl]

theorem cone_dot_neg (bound : ‖U - l • f.e‖ ≤ ε*|l|)
    (trans : ε*‖Z‖ ≤ inner ℝ f.e Z) (nl : l ≤ 0) : inner ℝ U Z ≤ 0 := by
  have b : ‖-U - (-l) • f.e‖ ≤ ε*|-l| := by
    rwa [neg_smul,neg_sub_neg,norm_sub_rev,abs_neg]
  simpa only [inner_neg_left,neg_nonneg] using cone_dot b trans (neg_nonneg.mpr nl)

/-- Orient by the common sign u and retain it on all increasing
secants. The result is a statement about score values. -/
theorem Estimate.one_way (h : Estimate s f O T i j K η ε ε₁ I)
    {V : Finset ι} {t : ι → ℝ} {P : ι → E}
    (loc : ∀ x ∈ V, InTube f O T K η I (P x))
    (trans : ∀ x ∈ V, ∀ y ∈ V, t x ≤ t y →
      ε*‖P y-P x‖ ≤ inner ℝ f.e (P y-P x)) :
    Comparisons.OneWay V t (fun z => s.f i (P z)-s.f j (P z)) := by
  obtain ⟨u,h⟩ := h
  have close (x : ι) (hx : x ∈ V) :
      ∃ l : ℝ, 0 < l*u ∧ ‖s.Q i (P x)-s.Q j (P x) - l • f.e‖ ≤ ε*|l| := by
    obtain ⟨r,hr,W,tube,eq⟩ := loc _ hx
    obtain ⟨l,pl,_,cone⟩ := h r hr
    rw [eq]
    exact ⟨l,pl,cone W tube⟩
  have eq (X Y : E) :
      2*((s.f i Y-s.f j Y)-(s.f i X-s.f j X)) =
      inner ℝ (s.Q i Y-s.Q j Y) (Y-X) + inner ℝ (s.Q i X-s.Q j X) (Y-X) := by
    simpa only [add_sub_cancel] using secant s i j X (Y-X)
  rcases le_total 0 u with pu|nu
  · left
    intro x hx y hy xy
    obtain ⟨l,pl,bl⟩ := close _ hx
    obtain ⟨m,pm,bm⟩ := close _ hy
    have d := trans _ hx _ hy xy
    linarith only [eq (P x) (P y),cone_dot bl d (pos_of_mul_pos_left pl pu).le,
      cone_dot bm d (pos_of_mul_pos_left pm pu).le]
  · right
    intro x hx y hy xy
    obtain ⟨l,pl,bl⟩ := close _ hx
    obtain ⟨m,pm,bm⟩ := close _ hy
    have d := trans _ hx _ hy xy
    have nl : l ≤ 0 := le_of_not_gt fun p => pl.not_ge (mul_nonpos_of_nonneg_of_nonpos p.le nu)
    have nm : m ≤ 0 := le_of_not_gt fun p => pm.not_ge (mul_nonpos_of_nonneg_of_nonpos p.le nu)
    linarith only [eq (P x) (P y),cone_dot_neg bl d nl,cone_dot_neg bm d nm]

theorem ordered {S : α → Site E} {V : Finset ι} {t : ι → ℝ} {P : ι → E}
    (pairs : ∀ i j, i ≠ j → Estimate s f O T (S i) (S j) K η ε ε₁ I)
    (loc : ∀ x ∈ V, InTube f O T K η I (P x))
    (trans : ∀ x ∈ V, ∀ y ∈ V, t x ≤ t y →
      ε*‖P y-P x‖ ≤ inner ℝ f.e (P y-P x)) :
    Comparisons.Ordered V t (fun i z => s.f (S i) (P z)) :=
  fun i j ne => (pairs i j ne).one_way loc trans

end Local
end Voronoi.Exponent
