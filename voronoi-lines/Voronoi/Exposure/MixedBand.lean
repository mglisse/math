import Voronoi.Exposure.Parabolic

/-!
# Uniform orders on all surviving mixed blocks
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

variable {i j : Fin (S.k+2)} {F : S.label → S.label → Prop} {u' : ℕ}

theorem band (seed : Frame R3) (cuts : Mixed.Cuts R3 q m D)
    (prec : Mixed.Precision (r.lower/2) (2*r.upper) J μ σ (2*ξ) (repeats (defects q D)) a)
    (sep : Separation r ξ R) {code : R3 → Fin b} {attr : Fin b × Fin b × Fin b}
    (close : Mesh code ξ) {A : Series S (S.rad N) (repeats (m+loss d (cap q))+2) (2*R)}
    (roles : RoleGraph S F i j) (ax : Axis S N C) (away : Away S N c) (fine : r.Fine ξ)
    (info : ∀ ⦃x y⦄, F x y → Tiny S r.δ x ∧ Huge S η y)
    (p : Common.Picks A (Mixed.tag S N code) attr F) :
    Count.Sparse univ F u' (Display.cost (repeats (m+loss d (cap q)) * repeats (defects q D))) := by
  let V := (Finset.univ : Finset (S.label × S.label)).filter (fun t => F t.1 t.2)
  have mem {x y} (g : F x y) : (x,y) ∈ V := mem_filter.mpr ⟨mem_univ _,g⟩
  by_cases ne : V.Nonempty
  case neg => exact Count.Sparse.empty fun x y g => ne ⟨_,mem g⟩
  obtain ⟨⟨x,y⟩,hp,best⟩ := exists_max_image V (fun t => Mixed.gap N (S.L t.1) (S.L t.2)) ne
  have pin : F x y := (mem_filter.mp hp).2
  obtain ⟨l,_,h,ci⟩ := p pin 0
  let v := S.T N l
  have uv : ‖v‖ = 1 := away.unit r.pc h.mem
  let H := Mixed.gap N (S.L x) (S.L y)
  obtain ⟨L,U,w⟩ := A.windows (by norm_num) (by linarith only [sep.two])
    (fun _ hi => away.pos r.pc hi)
  let Z := fun G : TestGraph S q => (∀ e, F (G.x e) (G.y e)) ∧ Has G x y
  have data (G) (g : Z G) : Slices G N v (Arc.direction N ξ (S.L x)) (Arc.direction N ξ (S.L y))
      H (Height.z N (S.L x).p) r ξ L U := by
    obtain ⟨z,tags⟩ := Common.choices p g.1
    exact slices ⟨ax,away,fine,fun f => (info (g.1 f)).1,fun f => (info (g.1 f)).2⟩
      sep close w g.2 (fun f => best _ (mem (g.1 f))) uv z
      (fun k f => congrArg (fun t => t.2.2) ((tags k f).trans ci.symm))
  obtain ⟨δ,wid⟩ := Outer.margin w.apart
  obtain ⟨Y,room,g⟩ := realize (prepare x y N v (Arc.direction N ξ (S.L x)) (Arc.direction N ξ (S.L y))
    (z N (S.L x).p) H wid.pos r.lower_pos (by linarith only [r.upper_bd] : 0 < r.upper)
    fine.pos w.pos U)
  let P := fun (G : TestGraph S q) (e : G.edge) (t : ℝ) =>
    Mixed.Hit (g.move G).A (g.move G).B (G.l e) (G.m e) N v t H (r.lower/2) (2*r.upper) (2*ξ)
  let good := fun (k : Fin (repeats (m+loss d (cap q)))) (G : TestGraph S q) =>
    ∀ t ∈ Icc (L k) (U k), ∀ e ∈ G.edges, P G e t
  refine Panel.blocks (C:=Z) roles pin good ?_ ?_ (fun _ z h => ⟨z,h⟩)
  · intro G z V bad
    exact wid.blocks G (S.rad N) (P:=P G) (cuts.first (g.move G) _ _ _ _ _ _)
      (seen g room (data G z)) V bad
  · intro k
    exact inside prec seed ax.unit (S.flat ax.unit l) uv fine.pos g room k (w.pos k) (w.long k)
      (fun G f => data G f.1) (fun _ f => f.1.2) (fun _ f => f.2) cuts

theorem stages (d : ℕ) (seed : Frame R3) (cuts : Mixed.Cuts R3 q m D)
    (big : 201 ≤ C) (pc : 0 < c) (low : c ≤ 1/100) (pos : 0 < η) (high : η ≤ 1/4) :
    Nonempty (Arc.Family R3 C c η (some d)) := by
  obtain ⟨r⟩ := Ratios.exists_of big pc low pos high
  obtain ⟨J,μ,σ,a,u,p,prec⟩ := precision (half_pos r.lower_pos)
    (by linarith only [r.upper_bd] : 1 ≤ 2*r.upper) (repeats (defects q D))
  obtain ⟨ξ,px,ux,fine⟩ := r.fine (half_pos p)
  obtain ⟨R,sep⟩ := separation r px
  obtain ⟨b,code,close⟩ := Exponent.mesh R3 1 (half_pos px)
  let γ := Fin b × Fin b × Fin b
  let size := Fintype.card γ*(repeats (m+loss d (cap q))+1)+1
  let cost := 16*(Fintype.card γ^size*Display.cost (repeats (m+loss d (cap q)) * repeats (defects q D)))
  refine ⟨r.δ,r.pd,r.sd,2*R*C/c,size,cost,?_⟩
  intro u S N A w B
  let Y := Mixed.radial A w pc (by linarith only [sep.two] : 0 < 2*R) B
  exact Common.coded Y (Mixed.tag S N code) (F:=fun x y => Tiny S r.δ x ∧ Huge S η y)
    (n:=repeats (m+loss d (cap q))+1) (Nat.lt_succ_self _)
    (fun _ _ _ _ _ roles info z =>
      band seed cuts (prec (2*ξ) (by linarith only [px]) (by linarith only [ux])) sep close roles A w fine info z)

end Parabolic

end
end Voronoi.Exposure
