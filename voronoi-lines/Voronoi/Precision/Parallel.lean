import Voronoi.Precision.Open
import Voronoi.Exposure.Stability
import Voronoi.Arbitrary.Lines

/-!
# Parallel lines stay broad on bounded sets
-/

namespace Voronoi.Precision

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {ι : Type} {L₁ : ι → Site R3} {M₀ : Finset (Finset ι)}
variable {r₀ : Finset ι → ℕ} {u₀ : ι × ι → ℕ}
open Arbitrary Filter
open scoped Topology
variable {B₀ : ι → Site R3} {j₀ : Type} {v₀ : j₀ ↪ ι}

def Room (i j : Site R3) (x : R3) :=
  ‖j.foot x-i.foot x‖ < 2*‖i.residual (j.foot x)‖

theorem parallel (i j : Site R3) (same : i.u = j.u ∨ i.u = -j.u)
    (apart : i.foot X = j.foot X → |inner ℝ i.u j.u| < 1) : Room i j X := by
  have b : i.foot X ≠ j.foot X := by
    intro e
    have d := apart e
    rcases same with a|a <;> simp [a,j.unit] at d
  have e : i.foot (j.foot X) = i.foot X := by
    have v : inner ℝ i.u (X-j.foot X) = 0 := by
      change inner ℝ i.u (j.residual X) = 0
      rcases same with a|a <;> simp [a]
    rw [inner_sub_right] at v
    rw [Site.foot,Site.station,← sub_eq_zero.mp v]
    rfl
  rw [Room,Site.residual,e]
  exact lt_mul_of_one_lt_left (norm_sub_pos_iff.mpr (Ne.symm b)) (by norm_num)

theorem open_room (i j : ι) :
    IsOpen {z : (ι → Site R3) × R3 | Room (z.1 i) (z.1 j) z.2} := by
  have c (i : ι) : Continuous (fun z : (ι → Site R3) × R3 => z.1 i) :=
    (continuous_apply i).comp continuous_fst
  have d := Exposure.foot_cont (c j) continuous_snd
  exact isOpen_lt (d.sub (Exposure.foot_cont (c i) continuous_snd)).norm
    (continuous_const.mul (d.sub (Exposure.foot_cont (c i) d)).norm)

theorem rooms {i j : ι} (d : Distinct L₁) (neq : i ≠ j)
    (same : (L₁ i).u = (L₁ j).u ∨ (L₁ i).u = -(L₁ j).u) (R : ℝ) :
    ∀ᶠ B in 𝓝 L₁, ∀ X, ‖X‖ ≤ R → Room (B i) (B j) X :=
  Exposure.tube (p:=L₁) (open_room i j) (fun X => parallel _ _ same (d _ _ neq X)) R

def Protected (L : ι → Site R3) (q : ℕ) (R : ℝ) :=
  ∀ i j, i ≠ j →
    (∀ X, ‖X‖ ≤ R → Room (L i) (L j) X) ∨
    1 ≤ ceiling q*Bundle.gap (L i).u (L j).u

theorem Protected.restrict (h : Protected L₁ q R) (e : j₀ ↪ ι) : Protected (L₁ ∘ e) q R :=
  fun i j ne => h (e i) (e j) (e.injective.ne ne)

theorem DistinctDirections.near [Fintype ι] (h : DistinctDirections L₁ q) (d : Distinct L₁) (R : ℝ) :
    ∀ᶠ B in 𝓝 L₁, Protected B (q+1) R := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases ne : i = j
  · exact Eventually.of_forall fun _ f => (f ne).elim
  rcases h i j ne with s|b
  · exact (rooms d ne s R).mono fun _ v _ => .inl v
  have large : 2 ≤ ceiling q := le_self_pow₀ (by norm_num) (by positivity)
  have e : 1 < ceiling (q+1)*Bundle.gap (L₁ i).u (L₁ j).u := by
    rw [twice,pow_two,mul_assoc]
    exact lt_of_lt_of_le (by norm_num : (1:ℝ) < 2*1)
      (mul_le_mul large b zero_le_one (zero_le_two.trans large))
  have g : Continuous (fun B : ι → Site R3 => ceiling (q+1)*Bundle.gap (B i).u (B j).u) := by
    unfold Bundle.gap
    fun_prop
  filter_upwards [continuousAt_const.eventually_lt g.continuousAt e] with B v _
  exact .inr v.le

end
end Voronoi.Precision
