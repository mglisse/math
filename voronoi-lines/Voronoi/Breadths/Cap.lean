import Voronoi.Breadths.Narrow

/-!
# Covering the sphere by caps
-/

namespace Voronoi.Breadths

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
open Tier Transverse
attribute [local instance] Exposure.geometry
open Breadth Bundle ContactOrder
open Ribbon (Edges Rows)
variable {ε τ : ℝ}

theorem cap (pv : Current.Profile μ V) (pz : Rate μ 0 P.labels) (a : 0 < τ) (p : Setup c ε η J)
    (g : 100*c ≤ (P.atQ 0).δ) (l : 1000*c ≤ τ^2) (u : 200*c ≤ τ) :
    Guard.Bound (χ:=χ) (Cap τ c) (Rate μ 2) := by
  have aligned : Guard.Bound (χ:=χ) (fun S => Spread S τ ∧ Aligned S c) (Rate μ 2) := by
    refine (Guard.Bound.from_feasible (AxisTests.wide pv pz (4/c))).split
      (narrow pv pz a p g l u) ?_
    rintro S ⟨q,b⟩
    let f := fun i => decide (S.r i ≤ 4/c*S.d i)
    refine ⟨f,?_⟩
    intro i _
    have sub : (S.piece f i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
    by_cases w : f i = true
    · exact .inl (fun _ m => of_decide_eq_true ((mem_fiber.mp m).2.trans w))
    refine .inr ⟨fun _ m => q _ (sub m),fun _ m _ h _ n _ y => b _ (sub m) _ h _ (sub n) _ y,?_⟩
    intro j m
    have d : 4/c*S.d j < S.r j := lt_of_not_ge
      (fun r => w ((mem_fiber.mp m).2.symm.trans (decide_eq_true r)))
    rw [div_mul_eq_mul_div] at d
    exact ((div_lt_iff₀ p.pos).mp d).le.trans_eq (mul_comm _ _)
  have facing : Guard.Bound (χ:=χ) (fun S => ∃ N, Spread (orient S N) τ ∧ Aligned (orient S N) c) (Rate μ 2) := by
    obtain ⟨f,s,h⟩ := aligned
    exact ⟨f,s,fun S ⟨N,l⟩ => h (orient S N) l⟩
  obtain ⟨m,r,small⟩ := mesh R3 1 (div_pos p.pos (by norm_num : (0:ℝ) < 4))
  refine facing.partition m ?_
  rintro S ⟨q,b⟩
  obtain ⟨x,d⟩ := S.choose_role 0
  let f := fun i => r (S.L (x i)).u
  refine ⟨Fin m,f,(card_le_univ _).trans (by simp),?_⟩
  intro i _
  let N := (S.L (x i)).u
  have sub : (S.piece f i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have near (j) (w : j ∈ (S.piece f i).M) (y) (e : y ∈ j) :
      ‖((S.L y).face N).u-N‖ ≤ c/2 := by
    have v := small _ _ (S.L (x j)).unit.le (S.L (x i)).unit.le (mem_fiber.mp w).2
    rw [← dist_eq_norm] at v
    rw [face_gap _ (S.L (x i)).unit]
    exact (gap_triangle _ (S.L (x j)).u _).trans (by
      linarith only [v,b _ (sub w) _ e _ (d _ (sub w)).1])
  refine ⟨N,spread_orient (S:=S.piece f i) (fun _ m => q _ (sub m)) N,?_⟩
  intro j m y h k v z t
  change ‖((S.L y).face N).u-((S.L z).face N).u‖ ≤ c
  have r := norm_sub_le_norm_sub_add_norm_sub ((S.L y).face N).u N ((S.L z).face N).u
  rw [norm_sub_rev N] at r
  linarith only [r,near j m y h,near k v z t]

end
end Voronoi.Breadths
