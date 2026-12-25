import Voronoi.PlaneCuts.Value
import Voronoi.Log.Layer

/-!
# Comparing a family of paths with all possible positions for the given four labels
-/

namespace Voronoi.PlaneCuts

open Finset Log Exponent Exponent.Nearest LiftedSlice ThomCuts
open scoped Classical
noncomputable section

variable {α β ι : Type} {v w : α → β} {S : Finset α} {x y : ℝ} {e f : α}
variable {n m k h : ℕ} {a : Layer v w R3} {R : ι → Layer v w R3}
variable {G : Gate R3} {A : β → Site R3} {s : β → Bool} {H : ι → ℝ}
variable {C : Choices (possible (n:=4)) n m}

def problem (v w : α → β) (G : Gate R3) (A : β → Site R3) (s : β → Bool)
    (e f : α) : Gate.Test 4 :=
  ⟨⟨⟨β,labels v w {e,f},labels_le.trans (Nat.add_le_add card_le_two card_le_two),A,v e,w e⟩,s⟩,G⟩

theorem member (t : x ∈ a.tracks.values e f) :
    possible (problem v w a.G a.A a.s e f) a.H x := by
  obtain ⟨_,⟨r,rfl⟩,u,_,h,z⟩ := t
  exact ⟨r.path.B u,⟨r.path.win u,h⟩,z⟩

theorem disjoint (ne : e ≠ f)
    (p : possible (problem v w a.G a.A a.s e f) a.H x)
    (q : possible (problem v w a.G a.A a.s f e) a.H x) : False := by
  obtain ⟨X,⟨h,i⟩,l⟩ := p
  obtain ⟨Y,⟨g,j⟩,t⟩ := q
  change a.G.Visit a.A (labels v w {e,f}) a.s (v e) (w e) X at h
  change a.G.Visit a.A (labels v w {f,e}) a.s (v f) (w f) Y at g
  rw [pair_comm f e] at g
  exact a.distinct ne (h.unique a.sk g (i.trans j.symm) (l.trans t.symm))

end
end Voronoi.PlaneCuts
