import Voronoi.SideRails.Extend

/-!
# Extensions are disjoint even when projected lines coincide
-/

namespace Voronoi.SideRails

open Finset Exponent Exponent.Mixed CenterSlice TiltedLevel
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {A : α → Site E} {B : β → Site E}
variable {i k : α} {j l : β} {f : Frame E}
variable {X Y P Q U N O : E} {t u s h a b c H L : ℝ} {D : Site E}
variable {F : Site E}

namespace End

variable (p : End A B i j f O L) (q : End A B k l f O L)

include p q in
theorem difference (d : i ≠ k) :
    ¬∀ s, chart f O (rail (A i) f O s) = chart f O (rail (A k) f O s) := by
  intro g
  rcases lt_trichotomy p.base q.base with h|h|h
  · have e := g q.base
    rw [q.at_s] at e
    exact p.apart q.support h q.limits.2.1.le e
  · have e := g p.base
    rw [p.at_s,h,q.at_s] at e
    exact p.distinct q d e
  have e := g p.base
  rw [p.at_s] at e
  exact q.apart p.support h p.limits.2.1.le e.symm

theorem separate (d : i ≠ k) (c : Clear (A i) (A k) f O L)
    (m : P ∈ p.segment) (n : Q ∈ q.segment) : chart f O P ≠ chart f O Q := by
  obtain ⟨s,u,rfl⟩ := m
  obtain ⟨t,v,rfl⟩ := n
  intro e
  have eq : along f O (rail (A i) f O s) = along f O (rail (A k) f O t) := congrArg Complex.im e
  rw [station p.dir,station q.dir] at eq
  subst t
  exact p.difference q d (c s ⟨p.limits.1.le.trans u.1,u.2⟩ e)

include p q in
theorem boundary (d : i ≠ k) (c : Clear (A i) (A k) f O L) :
    chart f O (rail (A i) f O (2*L)) ≠ chart f O (rail (A k) f O (2*L)) := by
  exact p.separate q d c p.joined.target_mem q.joined.target_mem

theorem opposite {k : β} {l : α} (r : End B A k l (turn f) O L)
    (m : P ∈ p.segment) (n : Q ∈ r.segment) : chart f O P ≠ chart f O Q := by
  intro e
  have b := p.limits.1.trans_le (p.limits_of m).1
  have a := r.limits.1.trans_le (r.limits_of n).1
  rw [turn_along] at a
  have eq : along f O P = along f O Q := congrArg Complex.im e
  linarith only [p.pos,a,b,eq]

end End

end
end Voronoi.SideRails
