import Voronoi.Envelope.Canonical

/-!
# Testing only the two active convex constraints
-/

namespace Voronoi.Envelope

open Finset Filter Exponent
open scoped Classical Topology
noncomputable section

variable {α : Type} {S : Finset α} {a b c k x : α}
variable {d e t u v w z l h : ℝ} {M T : Finset ℝ} {m n p q r s : ℕ}
variable {C : Sheet} {P Q : Obstacle} {L : α → Obstacle}

/-- Nonnegative coefficient on this ruling, up to a factor of two. -/
def Retained (P : Obstacle) (t : ℝ) :=
  (P.base.station (P.sheet.velocity t))^2 ≤
    (P.other.station (P.sheet.velocity t))^2

theorem expand_score (i : Site R3) (Y V : R3) (u : ℝ) :
    i.score (Y+u • V) = i.score Y + u*inner ℝ (i.foot Y) V + u^2*(i.station V)^2/2 := by
  simp only [Site.score,Site.foot,Site.atStation,Site.station,inner_add_right,
    inner_add_left,real_inner_smul_right,real_inner_smul_left]
  ring

theorem Retained.endpoint (r : Retained P t) (h : P.test t z = 0) :
    ∃ d ∈ sides, P.endAt d t z := by
  let V := P.sheet.velocity t
  let X := P.sheet.point t z
  have p := div_nonneg (sub_nonneg.mpr r) (by norm_num : (0:ℝ) ≤ 2)
  apply quadratic (B:=inner ℝ (P.other.foot X) V - inner ℝ (P.base.foot X) V) p
  intro w
  unfold Obstacle.test at h ⊢
  rw [P.sheet.offset t z w,expand_score,expand_score]
  dsimp only [V,X]
  rw [sub_eq_zero.mp h]
  ring

def Meet (L : α → Obstacle) (S : Finset α) (t z : ℝ) :=
  (∀ a ∈ S, (L a).test t z ≤ 0) ∧
  ∃ a ∈ S, ∃ b ∈ S, Retained (L a) t ∧ Retained (L b) t ∧
    (L a).test t z = 0 ∧ (L b).test t z = 0 ∧ Alone (L a) (L b) t z

theorem Meet.event (p : Meet L S t z) : ∃ c ∈ sides ×ˢ sides, Event L S c.1 c.2 t z := by
  obtain ⟨f,a,u,b,v,m,n,g,h,l⟩ := p
  obtain ⟨d,x,q⟩ := m.endpoint g
  obtain ⟨e,y,r⟩ := n.endpoint h
  exact ⟨(d,e),mem_product.mpr ⟨x,y⟩,f,a,u,b,v,l.touch ⟨q,r⟩⟩

end
end Voronoi.Envelope
