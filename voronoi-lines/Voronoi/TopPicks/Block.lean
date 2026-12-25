import Voronoi.TopPicks.Rows

/-!
# Keeping both scales in the incident order
-/

namespace Voronoi.TopPicks

open Finset Exponent Exponent.Count Exponent.Spatial Endpoint LocalGrid SpatialTree NodeRings
open scoped Classical
noncomputable section

variable {Z α β ι U : Type} [MetricSpace U] {V : Bool → Z → β} {e z : Z}
variable {K C : ℝ} {a : Bool} {n L : ℕ} {i j : Fin n} {u : ι → U}
variable {f : Z → Name α ι} {A : α × α → Finset ι} {R : Z → Annuli n (16*K)}
variable {O : Z → U} {X : Fin n → Z → U}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : Levels S}
variable {D m b : ℕ} {O₀ : Z → Node p} {X₀ P : Fin n → Z → Node p}

def length (D m : ℕ) := m*(D*2+1)

/-- The retained row can depend on the edge. For each window, its
upper scale is bounded by the distance to some row in that window. -/
theorem reduce (pk : Packing (E × ℝ) 32 D) (size : length D m ≤ n) (k : 0 ≤ K)
    (s : Distances V O₀ X₀ K) (d : DisjointPaths P X₀) :
    ∃ r : Fin m → Z → Fin n, Retained V O₀ (fun i e => X₀ (r i e) e)
      (fun i e => P (r i e) e) K := by
  obtain ⟨w,o⟩ := EscapeRows.windows (m:=m) (b:=D*2+1) size
  choose v u h using fun i e => minimum d pk (w i) (Nat.lt_succ_self _) e (O₀ e)
  let r (i : Fin m) (e : Z) := w i (v i e)
  refine ⟨r,⟨⟨fun _ _ => s.pos _ _,fun a e z x i => s.close a e z x _,
    fun a e z x i j l => s.later a e z x _ _ (o l _ _)⟩,?_⟩⟩
  intro a e z x i j l
  exact (mul_le_mul_of_nonneg_left (h i e).le k).trans (s.later a e z x _ _ (o l _ _))

theorem distinct (s : Distances V O₀ X₀ K) (k : 1 < K) (e : Z) :
    Function.Injective (fun i => X₀ i e) := by
  have g : StrictMono fun i => dist (X₀ i e) (O₀ e) := by
    intro i j h
    exact (lt_mul_of_one_lt_left (s.pos i e) k).trans_le (s.later false e e rfl _ _ h)
  exact fun _ _ h => g.injective (congrArg (fun x => dist x (O₀ e)) h)

end
end Voronoi.TopPicks
