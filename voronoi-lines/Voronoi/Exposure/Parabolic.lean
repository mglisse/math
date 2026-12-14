import Voronoi.Exposure.PolarWindow

/-!
# Applying the common mixed order at each surviving step
-/

namespace Voronoi.Exposure

open Finset Exponent Exponent.Nearest Set Filter
open scoped Classical Topology
noncomputable section

open Count Log Log.Panel
variable {d q n b m D k : ℕ} {S : Sample R3 (some d)} {G : TestGraph S q}
variable {Y : Layout S} {safe : Safety S} {W V : Finset S.label} {i j : S.label}
variable {δ ξ K H M R : ℝ} {N X O P Q T : R3} {L U : Fin n → ℝ}
open Exponent.Height Exponent.Mixed Log.Arc
namespace Parabolic
variable {v e e₁ e₂ : R3} {p t w C c η l u J μ σ : ℝ} {a : ℕ → ℝ} {r : Mixed.Ratios C c η}
variable {x y : S.label}

variable {L U : Fin (n+1) → ℝ} {Z : TestGraph S q → Prop}

theorem inside (h : Mixed.Precision (r.lower/2) (2*r.upper) J μ σ (2*ξ) b a)
    (seed : Frame R3) (unit : ‖N‖ = 1) (flat : z N v = 0) (uv : ‖v‖ = 1)
    (px : 0 < ξ) (g : Good Y safe) (room : Room Y N v e₁ e₂ x y p H r.lower r.upper ξ δ L U)
    (k : Fin (n+1)) (pl : 0 < L k) (len : 2*L k ≤ U k)
    (data : ∀ G, Z G → Slices G N v e₁ e₂ H p r ξ L U)
    (pin : ∀ G, Z G → Has G x y)
    (hits : ∀ G, Z G → ∀ t ∈ Icc (L k) (U k), ∀ e ∈ G.edges,
      Mixed.Hit (g.move G).A (g.move G).B (G.l e) (G.m e) N v t H (r.lower/2) (2*r.upper) (2*ξ))
    (cuts : Mixed.Cuts R3 q m D) : Panel Z (Fin b) (defects q D) := by
  refine Panel.nonempty ?_
  intro G₀ u
  have b := data G₀ u
  have gap : r.lower ≤ offset N H p (S.L x)-offset N H p (S.L y) := by
    obtain ⟨e,ex,ey⟩ := pin G₀ u
    rw [← ex,← ey]
    exact b.comp.gaps e
  have big : ξ ≤ 2*ξ := by linarith
  refine g.panel (C:=Z) (Arc.segment (q:=q) (S:=g.sites) (Z:=fun B => ∃ G, Z G ∧ g.move G = B)
    (x:=x) (y:=y) (e₁:=e₁) (e₂:=e₂) (P:=p) (H:=H) (N:=N) (v:=v)
    h seed unit flat uv pl len b.comp.pos ((b.cap k).trans big) ((b.shift k).trans big)
      ?_ ?_ ?_ (room.1 gap) ?_ cuts)
  · rintro _ ⟨G,f,rfl⟩
    exact role (S:=S) (Y:=Y) (f:=G.i) ((data G f).left k) (room.2.1 k) g G.i.injective
  · rintro _ ⟨G,f,rfl⟩
    exact role (S:=S) (Y:=Y) (f:=G.j) ((data G f).right k) (room.2.2.1 k) g G.j.injective
  · rintro _ ⟨G,f,rfl⟩
    exact pin G f
  · rintro _ ⟨G,f,rfl⟩
    exact hits G f

theorem seen (g : Good Y safe) (room : Room Y N v e₁ e₂ x y p H r.lower r.upper ξ δ L U)
    (w : Slices G N v e₁ e₂ H p r ξ L U)
    (k : Fin (n+1)) (ok : Clear S (labels G) (Outer.row (S:=S) (S.rad N) L U k))
    (e : G.edge) :
    ∃ t ∈ Icc (L k-δ) (U k+δ),
      Mixed.Hit (g.move G).A (g.move G).B (G.l e) (G.m e) N v t H (r.lower/2) (2*r.upper) (2*ξ) := by
  obtain ⟨W,a,b⟩ := w.seen k e
  obtain ⟨t,ht,u,y,f,l,j,z⟩ := room.2.2.2 k W (G.x e) (G.y e) (labels G) b
  exact ⟨t,ht,_,u,y,f,l,j,z,g.win (e:=e) (on_edge G e ok b.1 a)⟩

end Parabolic

end
end Voronoi.Exposure
