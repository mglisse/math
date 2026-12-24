import Voronoi.Bisectors.Planes

/-!
# Covering a bisector by at most two charts
-/

namespace Voronoi.Bisectors

open Finset Filter Exponent Envelope
open scoped Classical Topology
noncomputable section

variable {a b k : Site R3} {X Y V W U H O : R3} {f : Frame R3}
variable {s d t r z m n u v w y : ℝ} {C : Sheet}

theorem ordered (p : 0 ≤ inner ℝ a.u b.u) (e : a.foot X ≠ b.foot X) :
    Cover a b := by
  obtain ⟨O,f,s,d,r,g⟩ := data p e
  by_cases z : r = 0
  · subst r
    exact planes_cover g
  exact saddle_cover g z

theorem cover (p : a.foot X ≠ b.foot X) : Cover a b := by
  let c := b.face a.u
  have m : b.Same c := b.face_same _
  have x : a.foot X ≠ c.foot X := by rwa [m.foot]
  have z : 0 ≤ inner ℝ a.u c.u := by rw [real_inner_comm]; exact b.face_pos _
  obtain ⟨S,u,f,h⟩ := ordered z x
  refine ⟨S,u,?_,?_⟩
  · intro C v
    exact ⟨fun t w => ((f C v).tie t w).trans (m.score _),(f C v).inj⟩
  · intro Y eq
    obtain ⟨C,v,t,w,e,g⟩ := h Y (eq.trans (m.score _).symm)
    refine ⟨C,v,t,w,e,?_⟩
    intro k q
    apply g k
    unfold Strong
    rw [m.foot]
    exact q

/-- Two distinct tied contacts determine a family of at most two
sheets. A distant third line imposes an interval on the chosen ruling
whenever the projection of the first residual onto it is large enough. -/
theorem sheets (p : a.foot X ≠ b.foot X) :
    ∃ D : Finset Sheet, D.card ≤ 2 ∧ (∀ C ∈ D, Chart a b C) ∧
    ∀ Y, a.score Y = b.score Y → ∃ C ∈ D, ∃ t z, C.point t z = Y ∧
      ∀ k : Site R3, 4*‖a.foot Y-b.foot Y‖ < |k.station (a.residual Y)| →
        (a.station (C.velocity t))^2 ≤ (k.station (C.velocity t))^2 :=
  cover p

end
end Voronoi.Bisectors
