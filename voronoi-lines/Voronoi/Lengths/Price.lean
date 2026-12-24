import Voronoi.Lengths.Split

/-!
# Tracking the dependence on the power in the length condition
-/

namespace Voronoi.Lengths

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs
variable {b : Finset S.label → ℕ}
open Powers
variable {f : Frame R3} {o o' o₁ o₂ : Bool} {π : ℕ → ℕ}

def fee (n : ℕ) := Nat.log 2 (n+1)+1

theorem fee_pos (n : ℕ) : 0 < Lengths.fee n := by unfold Lengths.fee; positivity

theorem first (n : ℕ) : Tilted.fee (sufficient n) ≤ Lengths.fee n*16 := by
  have v := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n+1)
  have g : 2*sufficient n+105 < 2^(Nat.log 2 (n+1)+1+11) := by
    rw [pow_add _ _ 11]
    unfold sufficient exponent
    omega
  have e := Nat.log_lt_of_lt_pow (by omega) g
  unfold Lengths.fee Tilted.fee
  omega

theorem index (n : ℕ) : period (exponent n) ≤ 7*(Nat.log 2 (n+1)+1) := by
  have v := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n+1)
  have g : exponent n*4 < 2^(Nat.log 2 (n+1)+1+6) := by
    rw [pow_add _ _ 6]
    unfold exponent
    omega
  have e := (Nat.log_lt_of_lt_pow (by unfold exponent; omega) g)
  unfold period
  omega

theorem last (n : ℕ) : tags n ≤ Lengths.fee n*4592 := by
  have e := Lengths.index n
  unfold tags Lengths.fee
  omega

theorem bound_at {j₀ : ℕ} (V : Motion χ)
    (pv : ∀ b, Agreement.Bound j₀ (V.price b)) (pz : Agreement.Bound j₀ P.labels) (p : Rising.Units P c ε η J 1) :
    ∃ f, Agreement.Bound j₀ f ∧ ∀ n : ℕ, Guard.Pays (χ:=χ) (Last n c J)
      (fun l => Lengths.fee n*f l) := by
  obtain ⟨f,s,y⟩ := Accounts.count_at V pv pz p
  refine ⟨_,(Agreement.Bound.const 4592).mul s,?_⟩
  intro n S h
  have cost : Guard.Pays (χ:=χ) (Last n c J) (fun l => tags n*f l) := by
    apply (y (exponent n)).layers (fun _ => tags n)
    rintro T ⟨a,t,d⟩
    exact classes d
  refine (cost S h).trans (Nat.mul_le_mul_left _ ?_)
  dsimp only
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (Lengths.last _)

theorem bound (V : Motion χ) (p : Rising.Units P c ε η J 1) :
    ∃ f, Repetition.Small f ∧ ∀ n : ℕ, Guard.Pays (χ:=χ) (Last n c J)
      (fun l => Lengths.fee n*f l) := by
  obtain ⟨f,s,y⟩ := bound_at V (fun b => (V.slow b).iterated) P.slow.iterated p
  exact ⟨f,s.small,y⟩

end
end Voronoi.Lengths
