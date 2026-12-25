import Voronoi.StarLayers.Tournament

/-!
# Remembering the original vertex in each copy
-/

namespace Voronoi.StarLayers

open Finset Fast Homogeneous Cohesion
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {D : Bool → ι → α → ℕ}
variable {m n h d b k i M r p t : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}
variable {A : Bool → α → Finset α} {L : Bool → Finset ι}

def copy (V : Bool → α → β) (U : Bool → α → γ) (a : Bool) (e : α) := (V a e,U a e)

theorem base {V : Bool → α → β} (x : copy V U a e = copy V U a f) : V a e = V a f :=
  congrArg Prod.fst x

theorem size (s : Refines V E U F) (a : Bool) :
    (F.image (copy V U a)).card = (F.image (U a)).card := by
  have t : Set.InjOn Prod.snd ((F.image (copy V U a)) : Set (β × γ)) := by
    intro x m y n eq
    obtain ⟨e,j,rfl⟩ := mem_image.mp m
    obtain ⟨f,l,rfl⟩ := mem_image.mp n
    exact Prod.ext (s.same j l eq) eq
  have b := card_image_of_injOn t
  rw [image_image] at b
  exact b.symm

theorem copies_count (s : Refines V E U F) :
    vertices (copy V U) F = vertices U F := by
  unfold vertices
  convert congrArg₂ Nat.add (size s false) (size s true) using 1
  congr! 4

end
end Voronoi.StarLayers
