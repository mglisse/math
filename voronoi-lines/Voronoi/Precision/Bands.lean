import Voronoi.Precision.Geometry
import Voronoi.Precision.Charging

/-!
# Placing the marks into doubly exponential bands
-/

namespace Voronoi.Precision

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {b : Frame R3} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}

def ceiling (m : ℕ) := (2:ℝ)^(2^m : ℕ)

theorem one_le_ceiling (m : ℕ) : 1 ≤ ceiling m :=
  one_le_pow₀ (by norm_num)

theorem twice (m : ℕ) : ceiling (m+1) = ceiling m^2 := by
  rw [ceiling,ceiling,pow_succ (2:ℕ),pow_mul]

theorem allowance (m : ℕ) : 6*ceiling m ≤ ceiling (m+2) := by
  have b : 2 ≤ ceiling m := le_self_pow₀ (by norm_num) (by positivity)
  have e : 6 ≤ ceiling m^3 := by linarith only [pow_le_pow_left₀ (by norm_num) b 3]
  rw [twice,twice]
  linarith only [mul_le_mul_of_nonneg_right e (zero_le_two.trans b)]

def lower : ℕ → ℝ
  | 0 => 1
  | m+1 => ceiling m

theorem placed (p : Measurements S a t) (mi : i ∈ S.M) :
    ∃ b : ℕ, (∀ q : ℕ, t i ≤ ceiling q*S.d i → b ≤ q) ∧
      lower b*S.d i ≤ t i ∧ t i ≤ 2*(lower b)^2*S.d i := by
  have large : ∃ q : ℕ, t i ≤ ceiling q*S.d i := by
    obtain ⟨q,v⟩ := pow_unbounded_of_one_lt (t i/S.d i) (by norm_num : (1:ℝ) < 2)
    refine ⟨q,(div_le_iff₀ (S.positive_d _ mi)).mp (v.le.trans ?_)⟩
    exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.lt_two_pow_self (n:=q)).le
  refine ⟨Nat.find large,fun _ => Nat.find_min' large,?_⟩
  have h := Nat.find_spec large
  cases e : Nat.find large with
  | zero =>
    rw [e] at h
    simpa [lower,ceiling] using And.intro (diameter_le p mi) h
  | succ k =>
    have v := Nat.find_min large (show k < Nat.find large by omega)
    rw [e,twice] at h
    rw [lower]
    exact ⟨(lt_of_not_ge v).le,h.trans (by
      linarith only [mul_nonneg (sq_nonneg (ceiling k)) (S.positive_d _ mi).le])⟩

/-- It suffices that each mark has one pair as separated as the
allowance of any given pair requires. -/
def Allowed {ι : Type} [LinearOrder ι] (L : ι → Site R3) (u : ι × ι → ℕ)
    (i : Finset ι) :=
  ∀ e ∈ two i, ∃ x ∈ i, ∃ y ∈ i, 1 ≤ ceiling (u e)*Bundle.gap (L x).u (L y).u

/-- A diameter chord with a large transverse component is another
way of paying the constant first band. -/
def Broad (S : Sample R3 χ) (i : Finset S.label) :=
  ∃ x ∈ i, ∃ y ∈ i, S.d i ≤ 2*‖(S.L x).residual (S.Q i y)‖

theorem charges_of (p : Measurements S a t) (mi : i ∈ S.M) (b : Broad S i) :
    t i ≤ 2*S.d i := by
  obtain ⟨x,mx,y,my,h⟩ := b
  have v := h.trans (mul_le_mul_of_nonneg_left ((p.band _ mi).2 _ mx _ my) zero_le_two)
  apply le_of_mul_le_mul_right _ (S.positive_d _ mi)
  have w := mul_le_mul_of_nonneg_left v (p.pt _ mi).le
  linarith only [w,congrArg (fun z => z*S.d i) (p.size _ mi)]

theorem charged_or :
    ∃ f : ℕ → ℕ, Repetition.Small f ∧ ∀ (S : Sample R3 χ) (u : S.label × S.label → ℕ),
      (∀ i ∈ S.M, Allowed S.L u i ∨ Broad S i) →
      S.M.card ≤ (∑ e ∈ Count.support S.M, (u e+3))*f (levels S.n) := by
  obtain ⟨f,small,c⟩ := bound (χ:=χ)
  refine ⟨f,small,?_⟩
  intro S u lim
  obtain ⟨h,w⟩ := widths S
  obtain ⟨a,p,_⟩ := measurements (d₀:=S.d) (h₀:=h) (fun _ mi => ⟨rfl,w _ mi⟩)
  choose! r z size using (fun i mi => placed p (i:=i) mi)
  refine fees (r₀:=r) (u₀:=fun e => u e+2) ?_ ?_
  · intro i mi e me
    rcases lim _ mi with b | b
    case inr =>
      exact (z _ mi 0 (by simpa [ceiling] using charges_of p mi b)).trans (Nat.zero_le _)
    obtain ⟨x,mx,y,my,d⟩ := b _ me
    apply z _ mi
    refine aspect p mi mx my (zero_le_one.trans (one_le_ceiling _)) ?_
    have v := mul_le_mul_of_nonneg_right (allowance (u e))
      (Bundle.gap_nonneg (S.L x).u (S.L y).u)
    linarith only [d,v]
  intro j
  let I := S.M.filter fun i => r i = j
  have sub : I ⊆ S.M := filter_subset _ _
  refine c (S.within I sub) ⟨S.d,h,fun _ m => ⟨rfl,w _ (sub m)⟩,lower j,?_,?_⟩
  · cases j with
    | zero => exact zero_le_one
    | succ k => exact zero_le_one.trans (one_le_ceiling k)
  intro i mi
  rw [← (mem_filter.mp mi).2]
  exact size i (sub mi)

theorem charged :
    ∃ f : ℕ → ℕ, Repetition.Small f ∧ ∀ (S : Sample R3 χ) (u : S.label × S.label → ℕ),
      (∀ i ∈ S.M, Allowed S.L u i) →
      S.M.card ≤ (∑ e ∈ Count.support S.M, (u e+3))*f (levels S.n) := by
  obtain ⟨f,s,c⟩ := charged_or (χ:=χ)
  exact ⟨f,s,fun S u h => c S u (fun _ m => .inl (h _ m))⟩

end
end Voronoi.Precision
