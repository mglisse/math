import Voronoi.Guard.Pressure
import Voronoi.Nearby.Plan
import Voronoi.ContactOrder.Basic
import Voronoi.Exponent.GenericAxis

/-!
# A common cap for the normals, independent of the origin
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

open ContactOrder

def Cap (S : Sample R3 χ) := ∀ i ∈ S.M, ∀ x ∈ i, ∀ j ∈ S.M, ∀ y ∈ j,
  ‖normal S i x - normal S j y‖ ≤ 1/4

structure Patch (A H : ℝ) (S : Sample R3 χ) : Prop where
  turn : Turning A S
  high : 4000 ≤ H
  tiny : ∀ i ∈ S.M, H*S.d i < S.r i
  cap : Cap S

theorem normal_diff (m : i ∈ S.M) (h : x ∈ i) (n : y ∈ i)
    (tiny : 16*S.d i ≤ S.r i) : ‖normal S i x - normal S i y‖ ≤ 1/16 := by
  apply le_of_mul_le_mul_left _ (S.positive_r i m)
  rw [← Real.norm_of_nonneg (S.positive_r _ m).le,← norm_smul,smul_sub,
    residual m,residual m,sub_sub_sub_cancel_left,Real.norm_of_nonneg (S.positive_r _ m).le,← dist_eq_norm]
  have z : dist (S.Q i y) (S.Q i x) ≤ S.d i := (S.s.mark _ m).spread _ n _ h
  linarith only [z,tiny]

theorem patch (a : Turning A S) (high : 4000 ≤ H) (tiny : ∀ i ∈ S.M, H*S.d i < S.r i)
    (w : Finset S.label → S.label) (mem : ∀ i ∈ S.M, w i ∈ i)
    (close : ∀ i ∈ S.M, ∀ j ∈ S.M, ‖normal S i (w i)-normal S j (w j)‖ ≤ 1/8) : Patch A H S := by
  have b (i) (m : i ∈ S.M) : 16*S.d i ≤ S.r i := by
    linarith only [mul_le_mul_of_nonneg_right high (S.positive_d _ m).le,tiny i m,S.positive_d _ m]
  refine ⟨a,high,tiny,?_⟩
  intro i m x h j l y v
  have r := norm_sub_le_norm_sub_add_norm_sub (normal S i x) (normal S i (w i)) (normal S j y)
  have s := norm_sub_le_norm_sub_add_norm_sub (normal S i (w i)) (normal S j (w j)) (normal S j y)
  linarith only [s,r,normal_diff m h (mem i m) (b i m),normal_diff l (mem j l) v (b j l),close _ m _ l]

theorem Patch.sub (r : Patch A H S) (h : F ⊆ S.M) : Patch A H (S.within F h) :=
  ⟨r.turn.sub h,r.high,fun _ m => r.tiny _ (h m),
    fun _ m _ u _ l _ v => r.cap _ (h m) _ u _ (h l) _ v⟩

theorem normal_shift (S : Sample R3 χ) (O : R3) (i : Finset S.label) (x : S.label) :
    normal (S.inUnits O one_pos) i x = normal S i x := by
  change ((S.L x).inUnits O 1).normal (Site.moved O 1 (S.X i)) (S.r i/1) = _
  rw [Site.normal,Site.inUnits_residual,inv_one,one_smul,div_one]
  rfl

theorem Patch.shift (p : Patch A H S) (O : R3) : Patch A H (S.inUnits O one_pos) := by
  refine ⟨p.turn,p.high,?_,?_⟩
  · intro i m
    change H*(S.d i/1) < S.r i/1
    rw [div_one,div_one]
    exact p.tiny i m
  intro i m x h j l y v
  rw [normal_shift,normal_shift]
  exact p.cap _ m _ h _ l _ v

theorem view_normal (m : i ∈ S.M) (h : x ∈ i) (low : 10*‖S.Q i x‖ ≤ S.r i) :
    0 < ‖S.X i‖ ∧ ‖view S i-normal S i x‖ ≤ 1/4 ∧ |‖S.X i‖-S.r i| ≤ ‖S.Q i x‖ := by
  have v := (S.s.mark _ m).radius _ h
  change ‖S.X i-S.Q i x‖ = S.r i at v
  have z := abs_norm_sub_norm_le (S.X i) (S.X i-S.Q i x)
  rw [v,sub_sub_cancel] at z
  have l := (abs_le.mp z).1
  have pos : 0 < ‖S.X i‖ := by linarith only [l,low,S.positive_r _ m]
  refine ⟨pos,?_,z⟩
  have t := NearFoot.normalized (norm_normal m h) pos (S.positive_r _ m).le
  rw [residual m,sub_sub_cancel] at t
  apply le_of_mul_le_mul_left _ pos
  unfold view
  linarith only [t,l,low,norm_nonneg (S.Q i x)]

end
end Voronoi.Guard
