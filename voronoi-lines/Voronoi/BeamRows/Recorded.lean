import Voronoi.BeamRows.Stability
import Voronoi.RisingRows.Recorded

/-!
# Exposing all tested pairs while preserving the escape conditions
-/

namespace Voronoi.BeamRows

open Finset Exponent Exponent.Count Exponent.Nearest CenterSlice TiltedLevel RailSlice
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {n m q b d k : ℕ} {O : E} {f : Frame E}
variable {X P Q : Fin n → ι → E} {i j : Fin n}
variable {χ : Option ℕ} {S : Sample E χ} {G : TestGraph S q}

open Exposure Filter
open scoped Topology

variable {S : Sample R3 (some d)} {G : TestGraph S q} {f : Frame R3} {O : R3}
variable {W : Fin n → G.edge → Finset S.label}

/-- Actual records may have other winners. -/
structure Observed (G : TestGraph S q) (f : Frame R3) (O : R3)
    (W : Fin n → G.edge → Finset S.label) :
    Prop extends Rows f O (fun i e => S.X (W i e))
      (fun i e => S.Q (W i e) (G.x e)) (fun i e => S.Q (W i e) (G.y e)) where
  hit : ∀ i e, S.Hit (W i e) (G.x e) (G.y e)

theorem Observed.apart (p : Observed G f O W) {i j : Fin n} {e w : G.edge}
    (eq : W i e = W j w) : i = j := by
  have a := (p.hit i e)
  have b := (p.hit j w)
  have l : G.x e = G.x w := S.s.inj _ a.mem a.left (eq.symm ▸ b.left) (G.left _ _)
  have z : along f O (S.Q (W i e) (G.x e)) = along f O (S.Q (W j w) (G.x w)) := by rw [eq,l]
  rcases lt_trichotomy i j with u|u|u
  · exact ((p.advance u e w).ne z).elim
  · exact u
  exact ((p.advance u w e).ne z.symm).elim

theorem Observed.clean (p : Observed G f O W) (enough : b+loss d (cap q) ≤ n) :
    ∃ t : Fin b ↪o Fin n, ∀ i e, Available S (W (t i) e) (G.x e) (G.y e) (labels G) := by
  let band (i : Fin n) (r : Finset S.label) := ∃ e, W i e = r
  have sep : ∀ ⦃i j r⦄, band i r → band j r → i = j := by
    rintro i j r ⟨e,u⟩ ⟨w,v⟩
    exact p.apart (u.trans v.symm)
  obtain ⟨t,z⟩ := suborder (clear sep (labels_size G)) enough
  exact ⟨t,fun i e => on_edge G e (z i) ⟨e,rfl⟩ (p.hit _ e)⟩

theorem Observed.perturb (p : Observed G f O W) :
    ∀ᶠ Y in 𝓝 (start S), Rows f O (fun i e => point Y G (W i e) e)
      (fun i e => (Y.1 (G.x e)).foot (point Y G (W i e) e))
      (fun i e => (Y.1 (G.y e)).foot (point Y G (W i e) e)) := by
  apply Rows.stable p.toRows
  · intro i e
    unfold point
    fun_prop
  · intro i e
    apply Continuous.continuousAt
    unfold point
    apply foot_cont <;> fun_prop
  · intro i e
    apply Continuous.continuousAt
    unfold point
    apply foot_cont <;> fun_prop

end
end Voronoi.BeamRows
