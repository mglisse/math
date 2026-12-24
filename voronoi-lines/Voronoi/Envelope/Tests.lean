import Voronoi.Envelope.Sheet

/-!
# Two consequences of uniform real quantifier elimination
-/

namespace Voronoi.Envelope

open Finset Filter Exponent
open scoped Classical Topology
noncomputable section

variable {α : Type} {S : Finset α} {a b c k x : α}
variable {d e t u v w z l h : ℝ} {M T : Finset ℝ} {m n p q r s : ℕ}
variable {C : Sheet} {P Q : Obstacle} {L : α → Obstacle}

open RealAlgebra RealAlgebra.Context

def AgreeOff (s : ℕ) :=
  ∀ (P Q : Obstacle) (d : ℝ), ∃ D : Finset ℝ, D.card ≤ s ∧ ConstantOff (P.ok Q d) D

def Together (P Q : Obstacle) (d e t z : ℝ) :=
  P.endAt d t z ∧ Q.endAt e t z

def LiftOff (s : ℕ) :=
  ∀ (P Q : Obstacle) (d e : ℝ), ∃ D : Finset ℝ, D.card ≤ s ∧
    ChoiceOff (Together P Q d e) D

theorem agree_exists : ∃ s, AgreeOff s := by
  let A := Obstacle × Obstacle × ℝ
  have f : (line A).formula (fun a w => a.1.ok a.2.1 a.2.2 w) := by
    unfold Obstacle.ok Accepts
    have x := (scalar_line A).lift
    have y := (line A).last
    apply formula.exists_real
    exact (end_formula Prod.fst (fun a => a.2.2) x y).and
      ((test_poly (fun a => a.2.1) x y).le ((line A).next.scalar_real 0))
  obtain ⟨s,h⟩ := cuts f
  exact ⟨s,fun P Q d => h (P,Q,d)⟩

theorem lift_exists : ∃ s, LiftOff s := by
  let A := Obstacle × Obstacle × ℝ × ℝ
  let F (a : A) := Together a.1 a.2.1 a.2.2.1 a.2.2.2
  have f : (line A).next.formula (fun a w => F a w.1 w.2) := by
    have x := (scalar_line A).lift
    have y := (line A).last
    exact (end_formula Prod.fst (fun a => a.2.2.1) x y).and
      (end_formula (fun a => a.2.1) (fun a => a.2.2.2) x y)
  obtain ⟨s,h⟩ := choice (F:=F) f
  exact ⟨s,fun P Q d e => h (P,Q,d,e)⟩

end
end Voronoi.Envelope
