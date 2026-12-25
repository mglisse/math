import Voronoi.LocalWindows.Choose

/-!
# Charging disjoint groups of occurrences to their copies
-/

namespace Voronoi.LocalWindows

open Finset Timeline RankWords Endpoint
open scoped Classical
noncomputable section

variable {α β γ ι : Type} [LinearOrder ι]
variable {A : γ → Finset ι} {E : Finset γ} {f : γ → α × α} {P : α → Finset ι}
variable {p q s : Finset ι} {t v : ι}
variable {i j k L b D N M C : ℕ} {z w : Word k} {Q : ℕ → Finset (Word k)}
variable {r u : Fin (k+1) → ι} {x : Fin L → ι}
variable {U : α → Finset (Word k)} {Z : Type} [Fintype Z]
variable {e : Z → γ} {X : Fin b → Z → ι} {V : Bool → Z → β}

def Before (x y : Fin L → ι) := ∀ i j, x i < y j

omit [Fintype Z] in
theorem unique (d : 0 < k) {Y : Z → Fin L → ι} {y : Z → Fin (k+1) → Fin L}
    (order : Ordered (fun i z => Y z (y z i)) V)
    (apart : ∀ u v, e u = e v → u ≠ v → Before (Y u) (Y v) ∨ Before (Y v) (Y u)) :
    ∀ a u v, V a u = V a v → e u = e v → u = v := by
  intro a u v h c
  by_contra r
  let j : Fin (k+1) := ⟨1,by omega⟩
  have t : 0 < j := Fin.mk_lt_mk.mpr (by simp)
  rcases apart u v c r with x|x
  · exact (order a 0 j t v u h.symm).not_ge (x _ _).le
  exact (order a 0 j t u v h).not_ge (x _ _).le

theorem groups [Fintype α] (d : 0 < k) (p : Rule k L C M) (l : 1 < L)
    (size : ∀ a, width (P a) ≤ M) (c : Paid f A P E) (test : Test f A E (k+1) D)
    (m : ∀ z, e z ∈ E) (Y : Z → Fin L → ι)
    (r : ∀ z, StrictMono (Y z)) (v : ∀ z i, Y z i ∈ A (e z))
    (apart : ∀ u v, e u = e v → u ≠ v → Before (Y u) (Y v) ∨ Before (Y v) (Y u)) :
    Fintype.card Z ≤ D * (8*C * weight P) := by
  obtain ⟨U,price,hit⟩ := access p l size c
  choose y w supply using fun z => hit _ (m z) _ (r z) (v z)
  let V := fun a z => (side a (f (e z)),w z a)
  let X := fun i z => Y z (y z i)
  have ord : Ordered X V := by
    intro a i j h z b u
    have t := (supply b a).2
    have q := Prod.mk.inj u
    rw [← q.1,← q.2] at t
    exact (supply z a).2.compare t h
  have pay (a) : (univ.image (V a)).card ≤ 4*C * weight P :=
    vertices price _ _ fun z => (supply z a).1
  have typed (i) : Function.Injective (fun z => (e z,X i z)) := by
    intro z t ht
    obtain ⟨eq,h⟩ := Prod.mk.inj ht
    by_contra x
    rcases apart z t eq x with b|b
    · exact (b (y z i) (y t i)).ne h
    exact (b (y t i) (y z i)).ne h.symm
  refine (test _ _ e V X m (fun _ _ => v ..) (fun _ _ _ l => (Prod.mk.inj l).1)
    (unique d ord apart) typed ord).trans ?_
  apply Nat.mul_le_mul_left
  refine le_trans (b:=4*C*weight P + 4*C*weight P) ?_ (by exact le_of_eq (by ring))
  convert Nat.add_le_add (pay false) (pay true) using 1
  congr 3 <;> exact Subsingleton.elim _ _

end
end Voronoi.LocalWindows
