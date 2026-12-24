import Voronoi.Powers.Missing

/-!
# Checking only chords shorter than half the contact diameter
-/

namespace Voronoi.Powers

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs

def Reduced (k : ℕ) (S : Sample R3 χ) := ∀ i ∈ S.M, i.card = 3 ∧ ∀ x y, S.Hit i x y →
  ShortAt S i x y → S.d i ≤ (2*S.d i/Visits.width S i i)^k*width S i x y

theorem ratio_low (mi : i ∈ S.M) : 2 ≤ 2*S.d i/Visits.width S i i := by
  obtain ⟨x,y,f,_⟩ := Bundle.achieved mi
  have p := Visits.positive mi (Subset.refl _) (by rw [S.s.size _ mi]; omega)
  obtain ⟨u,l,v,r,d⟩ := (Visits.measured (S:=S) i (T:=i) ⟨x,f.left⟩).1
  apply (le_div_iff₀ p).mpr
  exact mul_le_mul_of_nonneg_left ((d.trans (side_le _ _ _ _)).trans (Aspect.span mi l r))
    zero_le_two

theorem long_power (f : S.Hit i x y) (a : Visits.width S i i ≤ 18*width S i x y) :
    S.d i ≤ (2*S.d i/Visits.width S i i)^5*width S i x y := by
  let R := 2*S.d i/Visits.width S i i
  have hz : 2 ≤ R := ratio_low f.mem
  have e := Visits.positive f.mem (Subset.refl _) (by rw [S.s.size _ f.mem]; omega)
  have w : 0 ≤ width S i x y := le_max_of_le_left (norm_nonneg _)
  have d : 2*S.d i = R*Visits.width S i i := (div_mul_cancel₀ _ e.ne').symm
  have l := mul_le_mul_of_nonneg_left a (zero_le_two.trans hz)
  have t := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_two hz 4)
    (mul_nonneg (zero_le_two.trans hz) w)
  change S.d i ≤ R^5*width S i x y
  linarith only [d,l,t,mul_nonneg (zero_le_two.trans hz) w]

theorem all_pairs (h : Reduced n S) (bad : ∀ i ∈ S.M, ¬Soft.Large S 4 i) :
    Mixed (Nat.log 2 (n+5)+3) S := by
  refine sufficient (ranges (n+5) ?_) bad
  intro i mi
  obtain ⟨sz,p⟩ := h _ mi
  refine ⟨sz,?_⟩
  intro x y g
  have b : 1 ≤ 2*S.d i/Visits.width S i i := one_le_two.trans (ratio_low mi)
  have w : 0 ≤ width S i x y := le_max_of_le_left (norm_nonneg _)
  rcases le_or_gt (S.d i) (2*length S i x y) with l|l
  · exact (long_power g (protect mi sz (bad i mi) g l)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ b (Nat.le_add_left _ _)) w)
  exact (p x y g l).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ b (Nat.le_add_right _ _)) w)

def Checked (p : ℕ) (S : Sample R3 χ) :=
  ∃ k, p = Nat.log 2 (k+5)+4 ∧ Reduced k S

theorem few_at (j₀ : ℕ) :
    ∃ f, Agreement.Bound j₀ f ∧ ∀ (S : Sample R3 χ) p, Checked p S →
      S.M.card ≤ (support S.M).card * (p*f (levels S.n)) := by
  obtain ⟨f,s,y⟩ := either_at j₀
  refine ⟨_,(Agreement.Bound.const 2).mul s,?_⟩
  rintro S _ ⟨k,rfl,h⟩
  let m := Nat.log 2 (k+5)+3
  have cap : Guard.Pays (χ:=χ) (Reduced k) (fun l => 2*((m+1)*f l)) := by
    refine (y m).layers (fun _ => 2) ?_
    intro T p
    let a (i) := decide (Soft.Large T 4 i)
    refine ⟨Bool,a,(card_le_univ _).trans (by decide : Fintype.card Bool ≤ 2),?_⟩
    intro i _
    have sub : (T.piece a i).M ⊆ T.M := fun _ h => (mem_fiber.mp h).1
    by_cases b : a i = true
    · right
      intro j mj
      have l : Soft.Large T 4 j := of_decide_eq_true ((mem_fiber.mp mj).2.trans b)
      exact ⟨l,fun e => False.elim (by have := (p _ (sub mj)).1; omega)⟩
    left
    refine all_pairs (n:=k) ?_ ?_
    · intro j mj
      obtain ⟨sz,v⟩ := p j (sub mj)
      exact ⟨sz,fun x y l => v x y ⟨sub l.mem,l.left,l.right,l.ne⟩⟩
    intro j mj w
    have e : Soft.Large T 4 j := w
    exact b ((mem_fiber.mp mj).2.symm.trans (decide_eq_true e))
  exact (cap S h).trans_eq (by dsimp only [m]; ring)

theorem few :
    ∃ f, Repetition.Small f ∧ ∀ (S : Sample R3 χ) p, Checked p S →
      S.M.card ≤ (support S.M).card * (p*f (levels S.n)) := by
  obtain ⟨f,s,y⟩ := few_at (χ:=χ) 1
  exact ⟨f,s.small,y⟩

end
end Voronoi.Powers
