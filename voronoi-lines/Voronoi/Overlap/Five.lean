import Voronoi.Overlap.Sizes

/-!
# Two successive jumps cannot fit in one size class
-/

namespace Voronoi.Log.Cut.Overlap

open Finset Exponent Exponent.Count
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}

theorem close_factor {p : Bool} (a : close s d p) (b : close s t p) (l : t < s) :
    t < 2*d := by
  cases p <;> simp only [close, Bool.false_eq_true, if_false, if_true] at a b <;> omega

theorem far_factor {p : Bool} {R d' s' : ℕ} (a : far s t d R p)
    (b : far s' t d' R p) (l : t ≤ s) (m : d' < t) : R*d' ≤ s := by
  cases p
  · have e : t < R*d := a.2.2
    exact (Nat.mul_le_mul_left R (m.trans e).le).trans (by rw [← mul_assoc,← sq]; exact a.1)
  · exact (show R*d' ≤ t from b.2.2).trans l

theorem far_twice {R l : ℕ} {p : Bool}
    (a : far s n d R p) (c : far s m l R p) (x : R*t < d) (y : R*l < t) : False := by
  have v := lt_of_le_of_lt (Nat.mul_le_mul_left R y.le) x
  have u := Nat.mul_le_mul_left (R^2) v.le
  rw [show R^2*(R*(R*l)) = R^4*l by ring] at u
  exact c.2.1.not_ge (u.trans a.1)

variable {v w : α → β} {E F S T : Finset α} {i : ι} {U W : Finset ι}
variable {e f g a c : α} {z : α → ℝ} {M : Measure β h}
variable {u : Group h}

/-- Three edges at one vertex. The second and third edges each have
a predecessor at their opposite endpoint. No order is prescribed
in advance at the common endpoint. -/
theorem Fit.impossible (p : Fit M v w S T z) (simple : SimplePair v w S)
    (cl : ∀ e ∈ S, Classified M (v e) (w e) u)
    (mg : g ∈ S) (mf : f ∈ S) (mc : c ∈ S) (me : e ∈ S) (ma : a ∈ S)
    (gf : v g = v f) (fc : v f = v c) (ef : w e = w f) (ac : w a = w c)
    (l : z g < z f) (r : z f < z c) (x : z e < z f) (y : z a < z c) : False := by
  have cg := cl _ mg
  have cf := cl _ mf
  have cc := cl _ mc
  have ce := cl _ me
  have ca := cl _ ma
  have u₁ := ce.2
  have u₂ := cf.2
  have u₃ := cc.2
  have u₄ := cg.2
  have u₅ := ca.2
  cases u with
  | inl t =>
    have gap := p.parts simple me mf mc ef fc.symm cf.1 ce.1 cc.1 x r
    simp only [sizes] at u₁ u₂ u₃
    rw [ef] at u₁ gap
    rw [← fc] at u₃ gap
    have low := close_factor u₁.2 u₂.2 cf.1.shorter
    have high := close_factor u₃.1 u₂.1 (cf.1.shorter.trans_le cf.1.longer)
    omega
  | inr t =>
    have a₁ := p.jump simple me mf mg ef gf cf.1 cg.1 x l
    have a₂ := p.jump simple ma mc mf ac fc cc.1 cf.1 y r
    simp only [sizes] at u₁ u₂ u₃ u₄ u₅
    have b₁ := ce.1.longer
    have b₂ := ca.1.longer
    rw [ef] at u₁ b₁
    rw [ac] at u₅ b₂
    have g₁ := (far_factor u₁ u₂ b₁ cf.1.shorter).trans_lt a₁
    have g₂ := (far_factor u₅ u₃ b₂ cc.1.shorter).trans_lt a₂
    rw [gf] at u₄ g₁
    rw [← fc] at u₃ g₂
    exact far_twice u₄ u₃ g₁ g₂

end
end Voronoi.Log.Cut.Overlap
