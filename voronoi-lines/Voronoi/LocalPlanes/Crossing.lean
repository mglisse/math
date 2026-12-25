import Voronoi.LocalPlanes.Sections

/-!
# Overlapping neighborhoods synchronize successive planes
-/

namespace Voronoi.LocalPlanes

open Finset Set Filter Exponent Exponent.Nearest Exponent.LiftedSlice Exponent.Count Exposure Exposure.Flow LinearSlice Log.Wall OffsetWalks OffsetOrder ParallelPlanes
open scoped Classical
noncomputable section

variable {d q b n m k h J : ℕ} {S : Sample R3 (some d)}
variable {W : Finset S.label} {i j : S.label} {N X Y : R3} {A : Site R3}
variable {s : S.label → Bool} {F : S.label → S.label → Prop} {r r' : Fin (S.k+2)}
variable {α : Type} {δ : α → S.label}
variable {E T : Finset (α × α)} {e g z : α × α}
variable {L H : α × α → Fin b → ℝ} {B : Fin b → α × α → ℝ}
variable {D : α × α → Fin b → Finset S.label} {t : Fin b}
variable {f : View}
open scoped Topology
variable {c : ℝ} {a : Bool}

structure Planes (S : Sample R3 (some d)) (E : Finset (α × α))
    (N : R3) (L H : α × α → Fin b → ℝ)
    (B : Fin b → α × α → ℝ) (k : ℕ) (c : ℝ) : Prop where
  lower : ∀ z i, H z i + c < B i z
  upper : ∀ z, ∀ ⦃i j⦄, i < j → B i z < L z j + c
  avoid : ∀ i z, Apart (frame S N c) N (B i z)
  inc : ∀ z, StrictMono (fun i => B i z)
  times : MiddleLayers.Times E univ B (AffineStars.zone k)

theorem Sections.planes (s : Sections S δ E N D L H k) (g : Active S N) (c : ℝ) :
    ∃ B, Planes S E N L H B k c := by
  choose B h u v using fun z => avoid (active g c) (L:=fun i => L z i + c)
    (H:=fun i => H z i + c) (fun _ _ l => add_lt_add_left (s.sep z l) c)
  refine ⟨fun i z => B z i,h,u,fun i z => v z i,?_,?_⟩
  · intro z i j l
    exact (u z l).trans ((add_lt_add_left (s.fit z j) c).trans (h z j))
  intro z _ i j _ _ l x a y b
  have p := mem_near.mp a
  have q := mem_near.mp b
  have e := s.at_edge _ p.last _ (mem_near.mpr p.flip) j false
  have f := s.at_edge _ q.last _ (mem_near.mpr q.flip) j false
  exact (u x l).trans ((add_lt_add_left (e.1.trans f.2) c).trans (h y j))

end
end Voronoi.LocalPlanes
