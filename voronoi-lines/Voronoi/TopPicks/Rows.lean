import Voronoi.TopPicks.Pack

/-!
# Spatial observations from disjoint paths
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

structure DisjointPaths (P X : Fin n → Z → Node p) : Prop where
  low : ∀ i e, P i e ≤ X i e
  apart : ∀ e i j c, P i e ≤ c → c ≤ X i e → P j e ≤ c → c ≤ X j e → i = j

structure Retained (V : Bool → Z → β) (O : Z → Node p)
    (X P : Fin n → Z → Node p) (K : ℝ) : Prop extends Distances V O X K where
  higher : ∀ a e z, V a e = V a z → ∀ i j, i < j →
    K*(P i e).radius ≤ dist (X j z) (O z)

theorem minimum (d : DisjointPaths P X₀) (pk : Packing (E × ℝ) 32 D)
    (r : Fin b ↪o Fin n) (size : D*2 < b) (e : Z) (y : Node p) :
    ∃ i j, (P (r i) e).radius < dist (X₀ (r j) e) y := by
  let t (i : Fin b) := P (r i) e
  let q (i : Fin b) := X₀ (r i) e
  haveI : Nonempty (Fin b) := Fin.pos_iff_nonempty.mp (by omega)
  obtain ⟨i,_,l⟩ := exists_min_image univ (fun j => (t j).height) univ_nonempty
  by_contra! h
  refine size.not_ge (pack (t:=t) (q:=q) (y:=y) pk (t i).height
    (fun j => d.low (r j) e) ?_ (fun _ => l _ (mem_univ _)) (h i))
  exact fun a b c x y z u => r.injective (d.apart e (r a) (r b) c x y z u)

end
end Voronoi.TopPicks
