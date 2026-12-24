import Voronoi.Propagation.Principle

/-!
# A one-sided station constraint on an entire component
-/

namespace Voronoi.Propagation

open Finset SpatialTree Exponent Canopy Watch Relation
open scoped Classical
noncomputable section

variable {ι : Type} {i j k : ι} {g : Net R3} {p q : ι → R3} {u v : Site R3}
variable {s e d : ι → ℝ} {a b B T ε : ℝ} {r : ι → ι → Prop}

variable {X : Sphere u} {hard : Prop}

def Applies (X : Sphere u) (v : Site R3) (B ε : ℝ) (hard : Prop)
    (Q : R3) (a : ℝ) :=
  ∃ (A : Sphere u) (L D : ℝ), A.q = Q ∧ a ≤ 1000*A.r*L ∧
    Input X v B L D ∧ Turn X A v L D ε ∧ (hard → Push X A v B D)

theorem Applies.test (a : Applies X v B ε hard (q i) (d i))
    (h : B + |position u X.q ε q i| ≤ d i) :
    position u X.q ε q i ≤ threshold hard B := by
  obtain ⟨A,L,D,z,n,c,t,w⟩ := a
  rw [position,← z] at h ⊢
  exact local_test c t w (h.trans n)

structure Passage (r : ι → ι → Prop) (g : Net R3) (p q : ι → R3) (d : ι → ℝ)
    (X : Sphere u) (v : Site R3) (B ε : ℝ) (hard : Prop) : Prop where
  positive : 0 < B
  sign : |ε| = 1
  member : ∀ i, p i ∈ g.S
  step : ∀ ⦃i j⦄, r i j → ∃ b, Link g p q i j b ∧ 10^21 * b ≤ d j
  valid : ∀ ⦃i j⦄, r i j → Applies X v B ε hard (q j) (d j)

namespace Passage
variable (h : Passage r g p q d X v B ε hard)
include h

theorem road : Road r g p q (position u X.q ε q) d B (threshold hard B) :=
  ⟨h.positive,threshold_size hard h.positive,h.step,h.member,position_le _ _ h.sign _,
    fun _ _ z => (h.valid z).test⟩

theorem follow (w : ReflTransGen r i j) (a : Applies X v B ε hard (q i) (d i))
    (room : B + dist (q i) X.q ≤ d i) :
    position u X.q ε q j ≤ threshold hard B + B/10^8 := by
  have t := position_le u X.q h.sign (fun b : Bool => if b then q i else X.q) true false
  simp only [position,if_true,Bool.false_eq_true,if_false,sub_self,mul_zero,sub_zero] at t
  exact h.road.follow w (a.test ((add_le_add le_rfl t).trans room))

end Passage

end
end Voronoi.Propagation
