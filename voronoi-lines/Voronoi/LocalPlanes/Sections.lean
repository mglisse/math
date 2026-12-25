import Voronoi.LocalPlanes.Table

/-!
# One family of open bands for each observer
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

theorem Display.sections (p : Display S δ E N D r r' k) : ∃ L H, Sections S δ E N D L H k := by
  have one (z : α × α) :
      ∃ L H : Fin b → ℝ, (∀ ⦃i j⦄, i < j → H i < L j) ∧ (∀ t, L t < H t) ∧
        (z ∈ E → ∀ e ∈ near E z (AffineStars.zone k), ∀ i a,
          inner ℝ (S.Q (D e i) (δ (ends a e))) N ∈ Ioo (L i) (H i)) := by
    by_cases h : z ∈ E
    case neg =>
      refine ⟨fun i => 2*(i.val:ℝ),fun i => 2*(i.val:ℝ)+1,?_,fun i => by linarith,
        fun m => (h m).elim⟩
      intro i j w
      have l : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast Fin.mk_lt_mk.mp w
      linarith only [l]
    let T := near E z (AffineStars.zone k)
    let e : ↥T := ⟨z,OffsetWalks.same h⟩
    haveI : Nonempty ↥T := ⟨e⟩
    let Q (i : Fin b) (x : ↥T × Bool) := inner ℝ (S.Q (D x.1.val i) (δ (ends x.2 x.1.val))) N
    obtain ⟨L,H,o,f⟩ := bands Q (fun _ _ l x y => p.sep z h l _ x.1.property _ y.1.property x.2 y.2)
    exact ⟨L,H,o,fun t => (f t (e,false)).1.trans (f t (e,false)).2,
      fun _ g v i a => f i (⟨g,v⟩,a)⟩
  choose L H s u v using one
  exact ⟨L,H,s,u,v⟩

end
end Voronoi.LocalPlanes
