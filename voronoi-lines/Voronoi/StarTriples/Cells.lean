import Voronoi.StarTriples.Arms

/-!
# Ordering the two neighbors from their own measurements
-/

namespace Voronoi.StarTriples

open Finset Endpoint Log Log.Cut Log.Cut.Overlap Compression
open scoped Classical
noncomputable section

variable {Z α β ι : Type} {E H : Finset Z} {V : Bool → Z → β} {l : Z → α × α}
variable {L n m k b : ℕ} {a : Bool} {e x y z : Z} {j : β}
variable {P Q : ι → Z → Z → Prop} {U W : Finset ι}

variable {M : Fin n → Z → α → ℝ} {t : Fin b ↪o Fin n}

structure Readings (l : Z → α × α) (M : Fin n → Z → α → ℝ)
    (e x z : Z) (t : Fin b ↪o Fin n) : Prop where
  forward : ∀ i w, w ∈ tri e x z → M (t i) w (l w).1 ≤ M (t i) w (l w).2
  earlier : ∀ i, ∃ w ∈ tri e x z, M (t i) w (l x).1 ≤ M (t i) w (l e).1
  later : ∀ i, ∃ w ∈ tri e x z, M (t i) w (l e).2 ≤ M (t i) w (l z).2

theorem readings (g : Bounded V l E L)
    (forward : ∀ i w, w ∈ E → M i w (l w).1 ≤ M i w (l w).2)
    (many : 4*b ≤ n)
    (test : ∀ ⦃e x z⦄, Path V l E e x z → ∀ t : Fin b ↪o Fin n,
      Readings l M e x z t → False) :
    ThinAt V E (cost n L) := by
  let P (i : Fin n) (e x : Z) := ∃ w, (w = e ∨ w = x) ∧ M i w (l x).1 ≤ M i w (l e).1
  let Q (i : Fin n) (e z : Z) := ∃ w, (w = e ∨ w = z) ∧ M i w (l e).2 ≤ M i w (l z).2
  have p : Total P := by
    intro i e x
    exact (le_total (M i e (l x).1) (M i e (l e).1)).imp
      (fun a => ⟨e,.inl rfl,a⟩) (fun a => ⟨e,.inr rfl,a⟩)
  have q : Total Q := by
    intro i e z
    exact (le_total (M i e (l e).2) (M i e (l z).2)).imp
      (fun a => ⟨e,.inl rfl,a⟩) (fun a => ⟨e,.inr rfl,a⟩)
  refine ordered g p q many ?_
  intro e x z path t h
  refine test path t ⟨fun i w m => forward _ _ (path.sub m),?_,?_⟩
  · intro i
    obtain ⟨w,u,v⟩ := (h i).1
    exact ⟨w,mem.mpr (u.imp_right Or.inl),v⟩
  intro i
  obtain ⟨w,u,v⟩ := (h i).2
  exact ⟨w,mem.mpr (u.imp_right Or.inr),v⟩

end
end Voronoi.StarTriples
