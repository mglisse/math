import Voronoi.Assignments.Geometry

/-!
# Orienting the lines in a cap
-/

namespace Voronoi.Assignments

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
open Copies Bundle Chords
variable {τ κ : ℝ} {β : Type}

theorem caps (p : Chords.Parameters P c B A K R) (pv : Current.Profile μ V) (pz : Rate μ 0 P.labels) (t : 5*c ≤ τ)
    (k : 0 < κ) (u : 20*B*(4*κ) ≤ c) (v : 402*(4*κ) ≤ (P.atQ 0).δ*(c/2)) :
    Guard.Bound (χ:=χ) (Cap τ κ) (Rate μ 2) := by
  have narrow : Guard.Bound (χ:=χ) (fun S => ChordsAt τ S ∧ (∀ i ∈ S.M, 201*S.d i < S.r i) ∧
      ∀ i ∈ S.M, ∀ x ∈ i, ∀ y ∈ i, gap (S.L x).u (S.L y).u ≤ κ) (Rate μ 2) := by
    have oriented : Guard.Bound (χ:=χ) (fun S => ∃ N, Chords.Geometry c (P.atQ 0).δ B (orient S N)) (Rate μ 2) := by
      obtain ⟨f,s,h⟩ := geometry p pv pz
      exact ⟨f,s,fun S ⟨N,l⟩ => h (orient S N) l⟩
    obtain ⟨m,r,close⟩ := mesh R3 1 k
    refine oriented.partition m ?_
    rintro S ⟨z,a,b⟩
    obtain ⟨x,q⟩ := S.choose_role 0
    let f := fun i => r (S.L (x i)).u
    refine ⟨Fin m,f,(card_le_univ _).trans (by simp),?_⟩
    intro i _
    have sub : (S.piece f i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
    refine ⟨_,face p t u v (fun _ _ _ e => z ⟨sub e.mem,e.left,e.right,e.ne⟩)
      (fun _ h => a _ (sub h)) (S.L (x i)).unit ?_⟩
    intro j h y l
    have d := close _ _ (S.L (x j)).unit.le (S.L (x i)).unit.le (mem_fiber.mp h).2
    rw [← dist_eq_norm] at d
    exact (gap_triangle (S.L y).u (S.L (x j)).u _).trans (by
      linarith only [d,b j (sub h) y l _ (q j (sub h)).1])
  refine (Guard.Bound.from_feasible (AxisTests.wide pv pz 201)).split narrow ?_
  rintro S ⟨h,b⟩
  let f := fun i => decide (S.r i ≤ 201*S.d i)
  refine ⟨f,?_⟩
  intro i _
  have sub : (S.piece f i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have eq (j) (m : j ∈ (S.piece f i).M) : f j = f i := (mem_fiber.mp m).2
  by_cases z : f i = true
  · exact .inl (fun _ m => of_decide_eq_true ((eq _ m).trans z))
  exact .inr ⟨fun _ _ _ e => h ⟨sub e.mem,e.left,e.right,e.ne⟩,
    fun _ m => lt_of_not_ge (fun e => z ((eq _ m).symm.trans (decide_eq_true e))),
    fun _ m => b _ (sub m)⟩

end
end Voronoi.Assignments
