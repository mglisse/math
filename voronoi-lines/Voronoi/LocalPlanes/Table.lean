import Voronoi.LocalPlanes.Bands
import Voronoi.ParallelPlanes.Cover

/-!
# Ordered contacts in graph neighborhoods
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

structure Table {χ : Option ℕ} (S : Sample R3 χ) (E : Finset (S.label × S.label))
    (N : R3) (D : S.label × S.label → Fin b → Finset S.label)
    (r r' : Fin (S.k+2)) (k : ℕ) : Prop where
  roles : RoleGraph S (SlicePlans.rel E) r r'
  swap : ∀ e ∈ E, D e.swap = D e
  hit : ∀ e ∈ E, ∀ t, S.Hit (D e t) e.1 e.2
  sep : ∀ z ∈ E, ∀ ⦃i j⦄, i < j →
    ∀ e ∈ near E z (AffineStars.zone k), ∀ g ∈ near E z (AffineStars.zone k), ∀ a a',
    inner ℝ (S.Q (D e i) (ends a e)) N < inner ℝ (S.Q (D g j) (ends a' g)) N

theorem Table.sub (p : Table S E N D r r' k) (l : T ⊆ E) : Table S T N D r r' k where
  roles := ⟨p.roles.diff,fun _ _ h => p.roles.color (l h)⟩
  swap := fun _ h => p.swap _ (l h)
  hit := fun _ h => p.hit _ (l h)
  sep := fun _ h _ _ w _ a _ v => p.sep _ (l h) w _ (mem_near.mpr ((mem_near.mp a).sub l))
    _ (mem_near.mpr ((mem_near.mp v).sub l))

variable {α : Type} {δ : α → S.label}
variable {E T : Finset (α × α)} {e g z : α × α}
variable {L H : α × α → Fin b → ℝ} {B : Fin b → α × α → ℝ}
variable {D : α × α → Fin b → Finset S.label} {t : Fin b}

/-- A table on vertices mapped to physical lines by δ. -/
structure Display {χ : Option ℕ} (S : Sample R3 χ) (δ : α → S.label) (E : Finset (α × α))
    (N : R3) (D : α × α → Fin b → Finset S.label)
    (r r' : Fin (S.k+2)) (k : ℕ) : Prop where
  roles : SlicePlans.Roles S δ E r r'
  swap : ∀ e ∈ E, D e.swap = D e
  hit : ∀ e ∈ E, ∀ t, S.Hit (D e t) (δ e.1) (δ e.2)
  sep : ∀ z ∈ E, ∀ ⦃i j⦄, i < j →
    ∀ e ∈ near E z (AffineStars.zone k), ∀ g ∈ near E z (AffineStars.zone k), ∀ a a',
    inner ℝ (S.Q (D e i) (δ (ends a e))) N < inner ℝ (S.Q (D g j) (δ (ends a' g))) N

theorem Table.display {E : Finset (S.label × S.label)}
    {D : S.label × S.label → Fin b → Finset S.label} (p : Table S E N D r r' k) :
    Display S id E N D r r' k := by
  refine ⟨⟨p.roles.diff,fun e m => p.roles.color (x:=e.1) (y:=e.2) m,?_⟩,
    p.swap,p.hit,p.sep⟩
  intro a e _ g _ eq ne h
  apply ne
  cases a
  · exact Prod.ext eq h
  exact Prod.ext h eq

structure Sections (S : Sample R3 (some d)) (δ : α → S.label) (E : Finset (α × α))
    (N : R3) (D : α × α → Fin b → Finset S.label)
    (L H : α × α → Fin b → ℝ) (k : ℕ) : Prop where
  sep : ∀ z, ∀ ⦃i j⦄, i < j → H z i < L z j
  fit : ∀ z t, L z t < H z t
  at_edge : ∀ z ∈ E, ∀ e ∈ near E z (AffineStars.zone k), ∀ i a,
    inner ℝ (S.Q (D e i) (δ (ends a e))) N ∈ Ioo (L z i) (H z i)

end
end Voronoi.LocalPlanes
