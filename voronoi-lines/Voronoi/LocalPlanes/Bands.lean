import Voronoi.SlicePlans.Film

/-!
# Opening gaps in a finite array
-/

namespace Voronoi.LocalPlanes

open Finset Set Filter Exponent Exponent.Nearest Exponent.LiftedSlice Exponent.Count Exposure Exposure.Flow LinearSlice Log.Wall OffsetWalks OffsetOrder ParallelPlanes
open scoped Classical
noncomputable section

variable {d q b n m k h J : ℕ} {S : Sample R3 (some d)}
variable {W : Finset S.label} {i j : S.label} {N X Y : R3} {A : Site R3}
variable {s : S.label → Bool} {F : S.label → S.label → Prop} {r r' : Fin (S.k+2)}
variable {E T : Finset (S.label × S.label)} {e g z : S.label × S.label}
variable {L H : S.label × S.label → Fin b → ℝ} {B : Fin b → S.label × S.label → ℝ}
variable {D : S.label × S.label → Fin b → Finset S.label} {t : Fin b}
variable {f : View}
open scoped Topology
variable {c : ℝ} {a : Bool}

theorem bands {α : Type} [Fintype α] [Nonempty α] (Q : Fin b → α → ℝ)
    (ord : ∀ ⦃i j⦄, i < j → ∀ x y, Q i x < Q j y) :
    ∃ L H : Fin b → ℝ, (∀ ⦃i j⦄, i < j → H i < L j) ∧
      ∀ i x, Q i x ∈ Ioo (L i) (H i) := by
  choose x u v using fun i => exists_min_image univ (Q i) univ_nonempty
  choose y w p using fun i => exists_max_image univ (Q i) univ_nonempty
  have good : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i j, i < j → Q i (y i) + δ < Q j (x j) - δ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i < j
    · have l := half_pos (sub_pos.mpr (ord h (y i) (x j)))
      filter_upwards [Ioo_mem_nhdsGT l] with δ g _
      linarith only [g.2]
    exact Eventually.of_forall fun _ g => (h g).elim
  have vv : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,o,h⟩ := (good.and vv).exists
  refine ⟨fun i => Q i (x i)-δ,fun i => Q i (y i)+δ,fun _ _ l => o _ _ l,?_⟩
  intro i t
  exact ⟨(sub_lt_self _ h).trans_le (v i t (mem_univ t)),
    (p i t (mem_univ t)).trans_lt (lt_add_of_pos_right _ h)⟩

end
end Voronoi.LocalPlanes
