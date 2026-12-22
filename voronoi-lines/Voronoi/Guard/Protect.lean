import Voronoi.Guard.Intrusion

/-!
# The protection lemma
-/

namespace Voronoi.Guard

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Nearby
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {N O X Y U V : R3}
variable {K H ξ C c η δ M R τ B : ℝ} {D n m k b q : ℕ} {u v f : ℕ → ℕ}
variable {i j a s l : Finset S.label} {x y : S.label}
variable {A J ρ ζ γ θ α : ℝ}
variable {P : Angles χ} {F : Finset (Finset S.label)}

/-- No ball of much larger radius has a winning contact close to this one. -/
def Protected (S : Sample R3 χ) (ρ : ℝ) (s : Finset S.label) (x : S.label) :=
  ∀ j ∈ S.M, ∀ y ∈ j, dist (S.Q j y) (S.Q s x) ≤ ρ*S.d s → S.r j ≤ 8*S.r s

theorem Protected.sub (e : Protected S ρ s x) (h : F ⊆ S.M) : Protected (S.within F h) ρ s x :=
  fun _ m => e _ (h m)

theorem Protected.back (e : Protected (S.inUnits O one_pos) ρ s x) : Protected S ρ s x := by
  intro j hj y hy d
  have t := e j hj y hy
  change dist (((S.L y).inUnits O 1).foot (Site.moved O 1 (S.X j)))
    (((S.L x).inUnits O 1).foot (Site.moved O 1 (S.X s))) ≤ ρ*(S.d s/1) →
    S.r j/1 ≤ 8*(S.r s/1) at t
  rw [Site.inUnits_foot,Site.inUnits_foot,Site.moved,Site.moved,inv_one,
    one_smul,one_smul,dist_eq_norm,sub_sub_sub_cancel_right,← dist_eq_norm,div_one,div_one,div_one] at t
  exact t d

theorem protect (p : Tuning P A H B K c M γ ρ) (w : Patch A H S)
    (a : Pair S (4*K) ρ i s) (h : ‖S.Q s x‖ ≤ ρ*S.d s) : Protected S ρ s x := by
  intro j hj y hy d
  by_contra! high
  have tiny : ‖S.Q j y‖ ≤ 2*ρ*S.d s := by
    rw [dist_eq_norm] at d
    linarith only [norm_le_norm_sub_add (S.Q j y) (S.Q s x),h,d]
  have sm : ‖S.Q j y‖ ≤ S.d s/10 := by
    linarith only [tiny,mul_le_mul_of_nonneg_right (reach_small p) a.right.pd.le,a.right.pd]
  have v := (S.s.mark _ hj).radius _ hy
  change ‖S.X j-S.Q j y‖ = S.r j at v
  have t := norm_sub_le (S.X j) (S.Q j y)
  rw [v] at t
  have ord : 2*‖S.X s‖ ≤ ‖S.X j‖ := by
    linarith only [t,high,sm,w.slim a.right.mem,(w.length a.right).1,a.right.pd]
  have l := lower a.right hj hy sm ord
  have u := intrusion p w a hj hy tiny high
  linarith only [l,u,a.right.ap,mul_le_mul_of_nonneg_right p.tiny a.right.ap.le]

end
end Voronoi.Guard
