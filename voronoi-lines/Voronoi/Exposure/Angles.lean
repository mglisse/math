import Voronoi.Exposure.PolarCodes
import Voronoi.AngularScale.Angles

/-!
# The constant-cost angular test with failed observations
-/

namespace Voronoi.Exposure

open Finset Exponent Exponent.Nearest Set Filter
open scoped Classical Topology
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

open Short Polar Count Angular AngularScale

/-- Widen the original intervals before moving any sites. Use
the perturbed offsets to order the endpoints, and the original
records to locate the steps that may be lost in each test. -/
theorem constant_angles (d : ℕ) :
    ∃ Z : Short.Angles (some d), ∃ l, Z.labels = fun _ => l := by
  obtain ⟨decomp⟩ := RealAlgebra.Context.angular 1
  obtain ⟨p,sc⟩ := scales decomp
  obtain ⟨m,h,w⟩ := frames Frame.euclidean p.pos
  let b := Fintype.card (Fin m × Bool)*layers (p.d.count + loss d 7)+1
  let l := 16*(enough m b * cost (layers (p.d.count + loss d 7)))
  have g : ∀ (u : ℕ) (S : Sample R3 (some d)) (N : R3), ‖N‖ = 1 →
      ∀ a c : Fin b → ℝ, (∀ t, 0 < a t) → (∀ t, a t ≤ c t) →
      (∀ ⦃t v⦄, t < v → 4*p.G*c t ≤ a v) →
      Sparse Finset.univ (Across S N (p.δ/2) a c) u l := by
    intro u S N unit a c pos valid gap
    let A := Across S N (p.δ/2) a c
    by_cases some : ∃ x y, A x y
    case neg => exact Sparse.empty fun x y e => some ⟨x,y,e⟩
    obtain ⟨i,j,e⟩ := some
    letI : Nonempty S.label := ⟨i⟩
    let l' (t) := a t/2
    let r' (t) := 2*c t
    have I : Intervals p l' r' := by
      unfold l' r'
      refine ⟨fun t => half_pos (pos _),fun t => by linarith only [pos t,valid t],?_,?_⟩
      · intro t
        obtain ⟨_,u,v⟩ := e t
        linarith only [v.1,u.cap,pos t]
      · intro t v o
        linarith only [gap o]
    have room (t) : Set.Icc (a t) (c t) ⊆ Set.Ioo (l' t) (r' t) := by
      intro x hx
      exact ⟨(half_lt_self (pos t)).trans_le hx.1,
        hx.2.trans_lt (by unfold r'; linarith only [pos t,valid t])⟩
    have diff ⦃x y⦄ (e : A x y) : S.color x ≠ S.color y := by
      obtain ⟨_,u,_⟩ := e ⟨0,Nat.succ_pos _⟩
      exact u.hit.ne_color
    obtain ⟨g,near⟩ := w N unit
    obtain ⟨Y,all,good⟩ := prepare S p g l' r'
    refine orient_edges (S:=S) (D:=Y.1) diff ?_
    intro T r s roles inc sorted
    refine coded p sc I roles good sorted g ?_ (Nat.lt_succ_self _)
    intro x y z
    apply code unit g h near all room
    rcases inc z with v|v
    · exact v
    · intro t
      obtain ⟨i,u,v⟩ := v t
      exact ⟨i,u.symm,v⟩
  let family : Log.Angle.Family R3 (some d) :=
    ⟨p.δ/2,half_pos p.pos,by linarith only [p.small],4*p.G,by linarith only [p.large],
      b,l,Nat.succ_pos _,fun u S N unit a c pos valid gap =>
        (g u S N unit a c pos valid gap).grow (Nat.le_mul_of_pos_right _ (Budget.levels_pos _))⟩
  exact ⟨⟨family,fun _ => l,Slow.const _,g⟩,l,rfl⟩

theorem angles (d : ℕ) : Nonempty (Short.Angles (some d)) :=
  (constant_angles d).nonempty

end
end Voronoi.Exposure
