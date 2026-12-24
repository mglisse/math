import Voronoi.Lengths.Sub

/-!
# Splitting the radii and aspect indices into separated classes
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

def period (N : ℕ) := Nat.log 2 (N*4)+1

def color (N m : ℕ) : Fin (period N) :=
  ⟨m % period N,Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem jump (h : color n m = color n l₀) (lt : m < l₀) :
    Tables.power n m ^4 ≤ ceiling l₀ := by
  have g : Nat.ModEq (period n) m l₀ := congrArg Fin.val h
  have enough := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) ((Nat.modEq_iff_dvd' lt.le).mp g)
  have v : n*4 < 2^period n := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  unfold Tables.power
  rw [← pow_mul]
  calc
    _ ≤ ceiling m ^ (2^period n : ℕ) := pow_le_pow_right₀ (one_le_ceiling _) v.le
    _ = ceiling (m+period n) := by rw [ceiling,ceiling,pow_add,pow_mul]
    _ ≤ ceiling l₀ := inc.monotone (by omega)

theorem times (same : ∀ i ∈ S.M, ∀ j ∈ S.M,
    Dyadic.color 40 (S.r i) = Dyadic.color 40 (S.r j)) :
    Markers.Times S univ (Accounts.band S) := by
  constructor
  · intro i j h
    have e := (Dyadic.band (S.positive_r _ i.property) rfl).2
    exact e.trans (mul_le_mul_of_nonneg_left ((zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show Dyadic.idx (S.r i.val) ≤ Dyadic.idx (S.r j.val) from h)).trans
        (Dyadic.lower (S.positive_r _ j.property))) zero_le_two)
  intro i _ j _ h
  exact (Dyadic.gap (by norm_num : (10:ℝ)^12 ≤ 2^40)
    (S.positive_r _ i.property) (S.positive_r _ j.property) (same _ i.property _ j.property) h).le

theorem bands (h : ∀ i ∈ S.M, Range (a i) (b i)) (same : ∀ i ∈ S.M, ∀ j ∈ S.M,
    color (exponent n) (b i) = color (exponent n) (b j)) (p : Measurements S a t) :
    Tables.Bands S a univ (exponent n) (fun i => b i.val) := by
  refine ⟨by unfold exponent; omega,fun i _ => (h _ i.property).high,?_,?_⟩
  · intro i _
    exact (mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_ceiling _) (by decide : (2:ℕ) ≠ 0))
      (p.pa _ i.property).le).trans (h _ i.property).low
  exact fun i _ j _ lt => jump (same _ i.property _ j.property) lt

end
end Voronoi.Lengths
