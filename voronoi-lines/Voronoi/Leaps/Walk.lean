import Voronoi.Leaps.Long

/-!
# Accumulating a fixed fraction of the pressure gap at every step
-/

namespace Voronoi.Leaps

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open ContactOrder hiding value
open ShortPairs Midpoints
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
variable {f : Frame R3} {s₁ : Bool} {w : Finset S.label → ℝ}
variable {b : Finset S.label → ℝ}
open TwoScales Precision
variable {W₀ : Chords.Table S n₀} {B₀ : Stations.Data S.label} {π : ℕ → ℕ}
variable {M₀ : ℕ}

def upper (S : Sample R3 χ) (b : Finset S.label → ℝ) (i : Finset S.label) := b i*S.d i

def Wide (S : Sample R3 χ) (a b : Finset S.label → ℝ) (m : ℕ)
    (F : S.label → S.label → Prop) (W₀ : Chords.Table S n₀) :=
  ∀ ⦃x y⦄, F x y → ∀ r, Long S a b m (W₀ r x y) x y

variable (p : Measurements S a t) (u : Wide S a b m F W₀) (h : 1 ≤ m)
    (pin : Pinned S O F (fun i _ _ => S.d i) W₀ R e)
    (sp : Powers.Spaced S (fun i => R*upper S b i) (fun i _ _ => S.d i) F W₀)
    (large : 10^30 ≤ R)
variable {r s : Fin n₀}
include p u h pin large

theorem uniform (l : F x y) (le : r ≤ s) : b (W₀ r x y) ≤ 450*b (W₀ s x y) := by
  have v := u l r
  have hi : S.d (W₀ r x y) ≤ S.d (W₀ s x y) := by
    rcases le.eq_or_lt with q|q
    · exact le_of_eq (by rw [q])
    exact (le_mul_of_one_le_left (S.positive_d _ v.hit.mem).le
      (show 1 ≤ R by linarith only [large])).trans (pin.grow l l q)
  refine root_le p v (u l s) (limit p v (u l s) hi ?_) h
  intro z g
  linarith only [dist_triangle (S.Q (W₀ r x y) z) O (S.Q (W₀ s x y) z),
    dist_comm (S.Q (W₀ s x y) z) O,pin.near l r z g,pin.near l s z g,hi]

include sp

theorem accumulate (l : F x y) (q : ℕ) (g : r.val + q = s.val) :
    (10^25*b (W₀ r x y))^q*S.d (W₀ r x y) ≤ S.d (W₀ s x y) := by
  induction q generalizing s with
  | zero =>
    have eq : r = s := Fin.ext (by omega)
    simp [eq]
  | succ q ih =>
    let j : Fin n₀ := ⟨r.val+q,by omega⟩
    have low : r ≤ j := by change r.val ≤ r.val+q; omega
    have high : j < s := by change r.val+q < s.val; omega
    have z := uniform p u h pin large l low
    have w := (u l j).large
    have v := (u l r).large
    have e₀ : 10^25*b (W₀ r x y) ≤ R*b (W₀ j x y) := by
      linarith only [z,w,mul_le_mul_of_nonneg_right large (by linarith only [w] : 0 ≤ b (W₀ j x y))]
    rw [pow_succ',mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left (ih (s:=j) rfl) (by linarith only [v])) ?_
    have f₀ := sp high l l
    dsimp only [upper] at f₀
    rw [← mul_assoc] at f₀
    exact (mul_le_mul_of_nonneg_right e₀ (S.positive_d _ (u l j).hit.mem).le).trans f₀

theorem full (l : F x y) (g : r.val + m = s.val) :
    Tilted.start t (W₀ r x y) ≤ S.d (W₀ s x y) := by
  refine le_trans ?_ (accumulate p u h pin sp large l m g)
  have w : (10:ℝ)^25 ≤ (10^25)^m := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10^25) h
  unfold Tilted.start
  rw [mul_pow,mul_assoc,←pressure_eq p (u l r)]
  exact mul_le_mul_of_nonneg_right w (p.pt _ (u l r).hit.mem).le

end
end Voronoi.Leaps
