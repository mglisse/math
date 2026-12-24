import Voronoi.Arena.Frame
import Voronoi.Exposure.Loss

/-!
# Preserving all weak comparisons in the direction we need
-/

namespace Voronoi.Arena

open Finset Exponent Exponent.Nearest Departure
open scoped Classical
noncomputable section

variable {f : Frame R3} {A B t r s δ K M α θ : ℝ} {O X Y N P Q : R3}
variable {ι : Type} {L L' : ι → Site R3} {a b c d i j : ι}
variable {I V : Finset ι} {u v w : Site R3}
variable {n m k h : ℕ} {l z : Fin n → ℝ} {e : Fin m ↪o Fin n} {p q : Fin n}

open Filter
open scoped Topology

structure Panel (f : Frame R3) (l : Fin n → ℝ) (L L' : ι → Site R3) : Prop where
  keeps : ∀ k i, Framed f (l k) (L i) → Aligned f (l k) (L' i)
  order : ∀ k i j, Axial.stat f L' l k i ≤ Axial.stat f L' l k j →
    Axial.stat f L l k i ≤ Axial.stat f L l k j

theorem panel [Fintype ι] (f : Frame R3) (L : ι → Site R3)
    (b : Axial.Windows patternFormat l z) : ∀ᶠ L' in 𝓝 L, Panel f l L L' := by
  have t : ∀ᶠ L' in 𝓝 L, ∀ k i, Framed f (l k) (L i) → Aligned f (l k) (L' i) := by
    refine eventually_all.mpr fun k => eventually_all.mpr fun i => ?_
    by_cases h : Framed f (l k) (L i)
    · exact (h.nearby (b₀:=fun B : ι → Site R3 => B i) (continuous_apply i) (b.pos k)).mono
        fun _ a _ => a
    exact Eventually.of_forall fun _ p => (h p).elim
  have s (k i) : ContinuousAt (fun B => Axial.stat f B l k i) L := by
    unfold Axial.stat Axial.view
    fun_prop
  have u : ∀ᶠ L' in 𝓝 L, ∀ k i j, Axial.stat f L' l k i ≤ Axial.stat f L' l k j →
      Axial.stat f L l k i ≤ Axial.stat f L l k j := by
    refine eventually_all.mpr fun k => eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : Axial.stat f L l k i ≤ Axial.stat f L l k j
    · exact Eventually.of_forall fun _ _ => h
    exact ((s k j).eventually_lt (s k i) (not_le.mp h)).mono fun _ v w => (v.not_ge w).elim
  filter_upwards [t,u] with _ y r
  exact ⟨y,r⟩

end
end Voronoi.Arena
