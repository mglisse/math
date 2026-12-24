import Voronoi.Propagation.Signed

/-!
# Ordinary and forced motion at a remote station
-/

namespace Voronoi.Propagation

open Finset SpatialTree Exponent Canopy Watch Relation
open scoped Classical
noncomputable section

variable {ι : Type} {i j k : ι} {g : Net R3} {p q : ι → R3} {u v : Site R3}
variable {s e d : ι → ℝ} {a b B T ε : ℝ} {r : ι → ι → Prop}

variable {X : Sphere u} {hard : Prop}

theorem Passage.bound (h : Passage r g p q d X v B ε hard)
    (w : ReflTransGen r i j) (a : Applies X v B ε hard (q i) (d i))
    (room : B + dist (q i) X.q ≤ d i) :
    position u X.q ε q j ≤ 10^5*B ∧
    (hard → position u X.q ε q j ≤ -(B/3000)) := by
  have t := h.follow w a room
  unfold threshold at t
  split at t
  · exact ⟨by linarith only [t,h.positive],fun _ => by linarith only [t,h.positive]⟩
  next y => exact ⟨by linarith only [t,h.positive],fun z => (y z).elim⟩

/-- It is enough for the applicability test to follow from arrival
at the station by any nonempty path, or from the initial observation. -/
theorem propagate (m : ReflTransGen r i j)
    (w : ∀ ⦃k l⦄, r k l → ∃ b, Link g p q k l b ∧ 10^21 * b ≤ d l)
    (mem : ∀ z, p z ∈ g.S)
    (a : ∀ z, ReflTransGen r i z → Applies X v B ε hard (q z) (d z))
    (room : B + dist (q i) X.q ≤ d i) :
    position u X.q ε q j ≤ 10^5*B ∧
    (hard → position u X.q ε q j ≤ -(B/3000)) := by
  let R (k l) := ReflTransGen r i k ∧ r k l
  have sub : ∀ z, ReflTransGen r i z → ReflTransGen R i z := by
    intro z z₀
    induction z₀ with
    | refl => exact .refl
    | tail x y ih => exact ih.tail ⟨x,y⟩
  have u := a i .refl
  obtain ⟨_,_,_,_,_,c,t,_⟩ := u
  have pass : Passage R g p q d X v B ε hard :=
    ⟨c.length,t.sign,mem,fun _ _ h => w h.2,fun _ _ h => a _ (h.1.tail h.2)⟩
  exact pass.bound (sub _ m) (a _ .refl) room

end
end Voronoi.Propagation
