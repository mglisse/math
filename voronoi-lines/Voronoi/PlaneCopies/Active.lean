import Voronoi.PlaneCopies.Count

/-!
# A small tilt preserves all the strict comparisons
-/

namespace Voronoi.PlaneCopies

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies Compression Exposure.Flow Towers
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N : R3} {t : Fin b ↪o Fin n}

open Filter
open scoped Topology

theorem perturb (S : Sample R3 (some d)) (u : ‖U‖ = 1) {P : R3 → Prop}
    (p : ∀ᶠ X in 𝓝 U, P X) : ∃ N, ‖N‖ = 1 ∧ Active S N ∧ P N := by
  obtain ⟨W,_,_,avoid⟩ := all_active S U u
  let Z (t : ℝ) := U+t • W
  have eq : Z 0 = U := by simp [Z]
  have c : Continuous Z := by unfold Z; fun_prop
  have p₀ : 0 < ‖Z 0‖ := by rw [eq,u]; exact zero_lt_one
  have v : ContinuousAt (fun t => Frame.direction (Z t)) 0 :=
    ((c.norm.continuousAt).inv₀ p₀.ne').smul c.continuousAt
  have z : ∀ᶠ t : ℝ in 𝓝 0, P (Frame.direction (Z t)) := by
    apply v.eventually
    simpa only [eq,Frame.direction,u,inv_one,one_smul] using p
  have g : ∀ᶠ t in 𝓝[>] (0:ℝ), Active S (Z t) := by
    refine eventually_all.mpr fun i => ?_
    have f : Continuous (fun t => inner ℝ (S.L i).u (Z t)) := by fun_prop
    by_cases h : inner ℝ (S.L i).u U = 0
    · filter_upwards [self_mem_nhdsWithin] with t b
      unfold Z
      rw [inner_add_right,h,zero_add,real_inner_smul_right]
      exact mul_ne_zero (show 0 < t from b).ne' (avoid i)
    exact ((f.continuousAt (x:=0)).eventually (isOpen_ne.eventually_mem
      (by simpa only [Set.mem_setOf,eq] using h))).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,a,k,l⟩ := (g.and (((c.norm.continuousAt.eventually_const_lt p₀).and
    z).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨_,Frame.dir_unit k,?_,l⟩
  intro i
  rw [Frame.direction,real_inner_smul_right]
  exact mul_ne_zero (inv_ne_zero k.ne') (a i)

theorem active [Fintype Z] (u : ‖U‖ = 1) (w : Separated T V E U k) :
    ∃ N, ‖N‖ = 1 ∧ Active S N ∧ Separated T V E N k := by
  apply perturb S u
  unfold Separated
  refine eventually_all.mpr fun x => eventually_all.mpr fun y => eventually_all.mpr fun p =>
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun h =>
    eventually_all.mpr fun a => eventually_all.mpr fun o => ?_
  have c : Continuous (fun X => inner ℝ (contact T i x a) X) := by fun_prop
  have f : Continuous (fun X => inner ℝ (contact T j y o) X) := by fun_prop
  exact c.continuousAt.eventually_lt f.continuousAt (w p h a o)

end
end Voronoi.PlaneCopies
