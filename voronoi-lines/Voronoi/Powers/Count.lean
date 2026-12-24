import Voronoi.Exposure.Standard
import Voronoi.Powers.Place
import Voronoi.Flight.Coordinates

/-!
# A logarithmic price for polynomial changes in width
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

def Cost (p : ℕ) (S : Sample R3 χ) := ∃ m, p = m+1 ∧ Law m S

theorem uniform_at (j₀ : ℕ) :
    ∃ f, Agreement.Bound j₀ f ∧ ∀ (S : Sample R3 χ) p, Cost p S →
      S.M.card ≤ (support S.M).card * (p*f (levels S.n)) := by
  obtain ⟨V,pv⟩ := Interleave.motion χ j₀
  obtain ⟨P,pz⟩ := Interleave.angles χ
  obtain ⟨c,ε,η,J,d⟩ := Rising.units P (le_refl 1)
  obtain ⟨f,s,y⟩ := framed_at V pv (pz _) d
  obtain ⟨B,u,b,r⟩ := Flight.reduce_cost_at V P (pv _) (pz _) d.toSetup
  refine ⟨_,(Agreement.Bound.const 2).mul (((Agreement.Bound.const B).mul s).add b),?_⟩
  rintro S _ ⟨m,rfl,h⟩
  have g : Guard.Pays (χ:=χ) (Flight.Framed (Law m) c J) (fun l => (m+1)*f l) := fun T => y T m
  have z := r (stable m) g S h
  refine z.trans (Nat.mul_le_mul_left _ ?_)
  exact (Nat.mul_le_mul_left 2 (Nat.add_le_add_left
    (Nat.le_mul_of_pos_left (u (levels S.n)) (by omega : 0 < m+1)) _)).trans_eq (by ring)

theorem uniform :
    ∃ f, Repetition.Small f ∧ ∀ (S : Sample R3 χ) p, Cost p S →
      S.M.card ≤ (support S.M).card * (p*f (levels S.n)) := by
  obtain ⟨f,s,y⟩ := uniform_at (χ:=χ) 1
  exact ⟨f,s.small,y⟩

theorem index (big : 2 ≤ R) (k : ℕ) :
    ∃ n, ceiling n ≤ R ∧ R^k ≤ ceiling (n+(Nat.log 2 k+2)) := by
  have ex : ∃ n, R < ceiling n := by
    obtain ⟨q,h⟩ := pow_unbounded_of_one_lt R (by norm_num : (1:ℝ) < 2)
    exact ⟨q,h.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.lt_two_pow_self (n:=q)).le)⟩
  have h := Nat.find_spec ex
  cases e : Nat.find ex with
  | zero =>
    rw [e,ceiling] at h
    norm_num at h
    exact False.elim (not_lt.mpr big h)
  | succ n =>
    refine ⟨n,le_of_not_gt (Nat.find_min ex (show n < Nat.find ex by omega)),?_⟩
    rw [e] at h
    have d := Nat.lt_pow_succ_log_self (by decide : 1 < 2) k
    calc
      _ ≤ ceiling (n+1)^k := pow_le_pow_left₀ (zero_le_two.trans big) h.le k
      _ ≤ ceiling (n+1)^(2^(Nat.log 2 k+1) : ℕ) :=
        pow_le_pow_right₀ (one_le_ceiling _) d.le
      _ = ceiling (n+(Nat.log 2 k+2)) := by
        rw [ceiling,← pow_mul,← pow_add,show n+1+(Nat.log 2 k+1) = n+(Nat.log 2 k+2) by omega]
        rfl

theorem of_power (k : ℕ)
    (law : ∀ i ∈ S.M, ∃ R : ℝ, 2 ≤ R ∧ ∀ x y, S.Hit i x y →
      R*width S i x y ≤ 2*ShortPairs.length S i x y ∧ S.d i ≤ R^k*width S i x y) :
    Cost (Nat.log 2 k+3) S := by
  choose! R big e using law
  choose! b lo hi using fun i mi => index (big i mi) k
  refine ⟨_,rfl,b,Bounds.of_pairs ?_ ?_⟩
  · intro i x y h
    have p : 0 ≤ width S i x y := le_max_of_le_left (norm_nonneg _)
    exact (e i h.mem x y h).2.trans (mul_le_mul_of_nonneg_right (hi _ h.mem) p)
  intro i x y h
  have p : 0 ≤ width S i x y := le_max_of_le_left (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_right (lo _ h.mem) p).trans (e i h.mem x y h).1

end
end Voronoi.Powers
