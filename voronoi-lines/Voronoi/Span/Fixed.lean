import Voronoi.Span.Spatial

/-!
# A diameter band at the origin needs only a fixed angle test
-/

namespace Voronoi.Span

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {N O Z X Y U : R3} {c δ ε η J L R K T D : ℝ}
variable {b n m q k h : ℕ} {P : Angles χ} {f g x y : ℕ → ℕ} {V : ℕ → Motion χ}
open Tier
attribute [local instance] Exposure.geometry

open Width

theorem fixed (P : Angles χ) (z : Rate μ 0 P.labels) :
    Feasible (χ:=χ) 0 (fun _ S => normalized S ∧ Positioned S) (Rate μ 2) := by
  let p := P.atQ 0
  let H := 8*radius p
  have large := bounded_terminal (χ:=χ) (C:=H) (by unfold H; linarith only [big p]) (Rate μ 2)
  have small : Feasible (χ:=χ) 0 (fun _ S => normalized S ∧ SmallDiameter H S) (Rate μ 2) := by
    refine (slim_stage (U₀:=Rate μ 2) P z.rise.rise (H:=H) le_rfl).mesh 1 (div_pos p.pos (by norm_num : (0:ℝ) < 8)) ?_
    rintro q S ⟨b,s⟩
    obtain ⟨y,mem⟩ := S.choose_role 0
    let X := fun j => (S.L (y j)).normal (S.X j) (S.r j)
    have unit (j) (hj : j ∈ S.M) : ‖X j‖ = 1 :=
      Site.unit_normal (S.positive_r _ hj) ((S.s.mark _ hj).radius _ (mem _ hj).1)
    refine ⟨X,fun i hi => (unit i hi).le,?_⟩
    intro U sub close
    exact represents ⟨hereditary S _ sub b,X,⟨s.sub sub,fun _ hj => unit _ (sub hj),
      fun _ hj => ⟨_,(mem _ (sub hj)).1,rfl⟩,
      fun i hi j hj => (close i hi j hj).trans (show p.δ/8 < p.δ/4 by linarith only [p.pos])⟩,close⟩
  refine large.dichotomy small ?_
  rintro _ S ⟨t,s⟩
  let c := fun i => decide (S.r i ≤ H*S.d i)
  refine ⟨c,?_⟩
  intro i _
  have sub : (S.piece c i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  by_cases a : S.r i ≤ H*S.d i
  · refine .inl ⟨⟨s.sub sub,?_⟩,1,one_pos,?_⟩
    · intro j hj
      have e : c j = c i := (mem_fiber.mp hj).2
      exact of_decide_eq_true (e.trans (decide_eq_true a))
    intro j hj
    simpa only [mul_one] using t j (sub hj)
  refine .inr ⟨hereditary S _ sub t,s.sub sub,?_⟩
  intro j hj
  have e : c j = c i := (mem_fiber.mp hj).2
  exact lt_of_not_ge (of_decide_eq_false (e.trans (decide_eq_false a)))

end
end Voronoi.Span
