import Voronoi.SignWords.Lists

/-!
# Constancy on the observations between exceptional real numbers
-/

namespace Voronoi.SignWords

open Finset ThomCuts
open scoped Classical
noncomputable section

variable {ι : Type} {W U J : Finset ι} {C : Finset ℝ} {a : ℝ} {H : ι → ℝ}
variable {i j : ι} {m b n : ℕ} {P : ι → Prop}

def Stable (U : Finset ι) (H : ι → ℝ) (C : Finset ℝ) (P : ι → Prop) :=
  ∀ ⦃i⦄, i ∈ U → ∀ ⦃j⦄, j ∈ U → (∀ z ∈ Set.uIcc (H i) (H j), z ∉ C) → P i → P j

theorem stable {Q : ℝ → Prop} (d : RealAlgebra.Context.ConstantOff Q C)
    (u : ∀ i ∈ U, P i ↔ Q (H i)) : Stable U H C P := by
  intro i l j s w p
  apply (u j s).mpr
  exact d w _ Set.left_mem_uIcc _ Set.right_mem_uIcc ((u i l).mp p)

theorem Stable.first (p : Stable U H C P) (l : ∀ z ∈ C, a ≤ z)
    (u : i ∈ U) (v : j ∈ U) (x : H i < a) (y : H j < a) : P i → P j := by
  apply p u v
  intro z e t
  exact (l z t).not_gt (e.2.trans_lt (max_lt x y))

theorem Stable.last (p : Stable U H C P) (a : ℝ) :
    Stable (U.filter fun i => a < H i) H (C.erase a) P := by
  intro i u j v w
  obtain ⟨l,x⟩ := mem_filter.mp u
  obtain ⟨r,y⟩ := mem_filter.mp v
  apply p l r
  intro z e t
  exact w z e (mem_erase.mpr ⟨((lt_min x y).trans_le e.1).ne',t⟩)

theorem Stable.constant (p : Stable U H ∅ P) (s : U ⊆ W) (m : ℕ) :
    ∃ J ∈ words W H m, ∀ i ∈ U, i ∈ J ↔ P i := by
  by_cases l : ∃ i ∈ U, P i
  · obtain ⟨i,u,v⟩ := l
    exact ⟨W,include_start W H m (by simp [words]),fun _ k =>
      ⟨fun _ => p u k (by simp) v,fun _ => s k⟩⟩
  exact ⟨∅,include_start W H m (by simp [words]),fun i k =>
    ⟨fun h => (notMem_empty _ h).elim,fun h => (l ⟨i,k,h⟩).elim⟩⟩

end
end Voronoi.SignWords
