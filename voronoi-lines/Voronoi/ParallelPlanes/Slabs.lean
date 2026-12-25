import Voronoi.ParallelPlanes.Signs

/-!
# All witnesses in the slabs give simultaneous open bands
-/

namespace Voronoi.ParallelPlanes

open Finset Set Filter Exponent Exponent.Nearest Exponent.LiftedSlice Exponent.Count Exposure Exposure.Flow LinearSlice Log.Wall RowPlanes
open scoped Classical
noncomputable section

variable {d q b n m k h J : ℕ} {S : Sample R3 (some d)}
variable {W : Finset S.label} {i j : S.label} {N X Y : R3} {A : Site R3}
variable {s : S.label → Bool} {F : S.label → S.label → Prop} {r r' : Fin (S.k+2)}
variable {l u p z a c : ℝ} {L H B : Fin b → ℝ} {t : Fin b}
open scoped Topology

def Cross (S : Sample R3 (some d)) (F : S.label → S.label → Prop) (N : R3)
    (s : S.label → Bool) (L H P Q : Fin b → ℝ) :=
  ∀ ⦃i j⦄, F i j → ∀ t, ∃ W, Pass S s i j W (P t) (Q t) ∧
    ∀ x, x = i ∨ x = j → inner ℝ (S.Q W x) N ∈ Ioo (L t) (H t)

theorem slabs (v : ‖N‖ = 1) (g : Active S N)
    (a : Across S F N L H) :
    ∀ᶠ z : ℝ in atTop, Cross (frame S N z) F N (sign S N)
      (fun t => L t+z) (fun t => H t+z) (adjusted z ∘ L) (adjusted z ∘ H) := by
  have good : ∀ᶠ z : ℝ in atTop, ∀ (i : S.label) (W : Finset S.label) (t : Fin b),
      inner ℝ (S.Q W i) N ∈ Ioo (L t) (H t) →
      Within (sign S N i) (adjusted z (L t)) (adjusted z (H t))
        ((frame S N z).L i) ((frame S N z).X W) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun W => eventually_all.mpr fun t => ?_
    by_cases h : inner ℝ (S.Q W i) N ∈ Ioo (L t) (H t)
    · exact (within v g h).mono fun _ m _ => m
    exact Eventually.of_forall fun _ u => (h u).elim
  filter_upwards [good] with z f
  intro i j e t
  obtain ⟨W,b,h⟩ := a e t
  refine ⟨W,⟨⟨b.mem,b.left,b.right,b.ne⟩,f i W t (h _ (.inl rfl)),
    f j W t (h _ (.inr rfl))⟩,?_⟩
  intro x u
  rw [height v]
  exact ⟨add_lt_add_left (h x u).1 _,add_lt_add_left (h x u).2 _⟩

end
end Voronoi.ParallelPlanes
