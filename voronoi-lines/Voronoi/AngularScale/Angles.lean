import Voronoi.AngularScale.Coded
import Voronoi.Short.Resources

/-!
# The angular test has a constant cost
-/

namespace Voronoi.AngularScale

open Short Finset Exponent Exponent.Count Exponent.Nearest Angular Polar
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m b q u : ℕ} {S : Sample E} {F : S.label → S.label → Prop}
variable {r s : Fin (S.k+2)} {a c : Fin b → ℝ} {N : E}

theorem angles : Nonempty Short.Angles := by
  obtain ⟨d⟩ := RealAlgebra.Context.angular 1
  obtain ⟨p,sc⟩ := scales d
  obtain ⟨m,h,w⟩ := frames Frame.euclidean p.pos
  let b := Fintype.card (Fin m × Bool)*layers p.d.count+1
  let l := 16*(enough m b * cost (layers p.d.count))
  have g : ∀ (u : ℕ) (S : Sample R3) (N : R3), ‖N‖ = 1 →
      ∀ a c : Fin b → ℝ, (∀ t, 0 < a t) → (∀ t, a t ≤ c t) →
      (∀ ⦃t v⦄, t < v → p.G*c t ≤ a v) →
      Sparse Finset.univ (Across S N p.δ a c) u l := by
    intro u S N unit a c pos valid gap
    let A := Across S N p.δ a c
    by_cases some : ∃ x y, A x y
    case neg => exact Sparse.empty fun x y e => some ⟨x,y,e⟩
    obtain ⟨i,j,e⟩ := some
    letI : Nonempty S.label := ⟨i⟩
    have I : Intervals p a c := by
      refine ⟨pos,valid,?_,gap⟩
      intro t
      obtain ⟨_,u,v⟩ := e t
      exact v.1.trans u.cap
    have diff ⦃x y⦄ (e : A x y) : S.color x ≠ S.color y := by
      obtain ⟨_,u,_⟩ := e ⟨0,Nat.succ_pos _⟩
      exact u.hit.ne_color
    obtain ⟨g,near⟩ := w N unit
    refine orient_edges (S:=S) (D:=S.L) diff ?_
    intro T r s roles inc sorted
    refine coded p sc I roles sorted unit ?_ g h near (Nat.lt_succ_self _)
    intro x y z t
    rcases inc z with v|v
    · exact v t
    · obtain ⟨i,u,v⟩ := v t
      exact ⟨i,u.symm,v⟩
  let family : Log.Angle.Family R3 :=
    ⟨p.δ,p.pos,by linarith only [p.small],p.G,p.large,b,l,Nat.succ_pos _,
      fun u S N unit a c pos valid gap =>
        (g u S N unit a c pos valid gap).grow (Nat.le_mul_of_pos_right _ (Budget.levels_pos _))⟩
  exact ⟨family,fun _ => l,Slow.const _,g⟩

end
end Voronoi.AngularScale
