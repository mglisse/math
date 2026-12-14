import Voronoi.Exponent.MixedTest
import Voronoi.Log.Parabolic
import Voronoi.Log.Peak

/-!
# Uniform orders for the mixed case on all intermediate scales
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
open Set Nearest Local Height Mixed
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E} {G : TestGraph S q} {Z : TestGraph S q → Prop}
variable {u : Units E} {N v e₁ e₂ : E} {c K J H P ξ μ σ C η R : ℝ}
variable {x y : S.label} {D : ℕ} {a : ℕ → ℝ} {r : Mixed.Ratios C c η}

namespace Arc

open Panel
variable {b n D : ℕ} {u' : ℕ} {i j : Fin (S.k+2)} {F : S.label → S.label → Prop}
variable {L U : Fin (n+1) → ℝ} {A : Series S (S.rad N) (n+1+2) (2*R)}

theorem inside (d : Mixed.Precision r.lower r.upper J μ σ ξ n a) (seed : Frame E)
    (unit : ‖N‖ = 1) (flat : z N v = 0) (uv : ‖v‖ = 1)
    {j : ℕ} {L U : Fin (j+1) → ℝ} {A : Series S (S.rad N) (j+1+2) (2*R)}
    (w : Series.Windows A 2 R L U) (k : Fin (j+1))
    (data : ∀ G, Z G → Slices G N v e₁ e₂ H P r ξ L U)
    (pin : ∀ G, Z G → Has G x y)
    (hits : ∀ G, Z G → ∀ t ∈ Icc (L k) (U k), ∀ e ∈ G.edges,
      Mixed.Hit G.A G.B (G.l e) (G.m e) N v t H r.lower r.upper ξ)
    (cuts : Mixed.Cuts E q m D) : Panel Z (Fin n) (defects q D) := by
  refine Panel.nonempty ?_
  intro G h
  have b := data G h
  have ph := b.comp.pos
  have shift := b.shift k
  have cap := b.cap k
  have gap : r.lower ≤ offset N H P (S.L x)-offset N H P (S.L y) := by
    obtain ⟨e,ex,ey⟩ := pin G h
    rw [← ex,← ey]
    exact b.comp.gaps e
  obtain ⟨u,rfl,sc,bw,rfl⟩ := units unit ph (w.pos k) (cap.trans d.small) P
  have sub : Icc u.B (2*u.B) ⊆ Icc (L k) (U k) := by
    rw [bw]
    exact Icc_subset_Icc le_rfl (w.long k)
  rw [← bw] at sc shift cap
  exact interval d seed ph sc cap shift flat uv
    (fun G g => ((data G g).left k).subset sub) (fun G g => ((data G g).right k).subset sub)
    pin gap (fun G g t ht => hits G g _ (sub ht)) (fun G => cuts.second G u)

theorem band (seed : Frame E) (cuts : Mixed.Cuts E q m D)
    (d : Mixed.Precision r.lower r.upper J μ σ ξ (repeats (defects q D)) a)
    (sep : Separation r ξ R) {code : E → Fin b} {attr : Fin b × Fin b × Fin b}
    (close : Mesh code ξ) {A : Series S (S.rad N) (repeats m+2) (2*R)}
    (roles : RoleGraph S F i j) (ax : Axis S N C) (away : Away S N c) (fine : r.Fine ξ)
    (info : ∀ ⦃x y⦄, F x y → Tiny S r.δ x ∧ Huge S η y)
    (p : Common.Picks A (Mixed.tag S N code) attr F) :
    Count.Sparse univ F u' (Display.cost (repeats m * repeats (defects q D))) := by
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
  have data (G) (g : Z G) : Slices G N v (direction N ξ (S.L x)) (direction N ξ (S.L y))
      H (Height.z N (S.L x).p) r ξ L U := by
    obtain ⟨z,tags⟩ := Common.choices p g.1
    exact slices ⟨ax,away,fine,fun f => (info (g.1 f)).1,fun f => (info (g.1 f)).2⟩
      sep close w g.2 (fun f => best _ (mem (g.1 f))) uv z
      (fun k f => congrArg (fun t => t.2.2) ((tags k f).trans ci.symm))
  let P := fun (G : TestGraph S q) (e : G.edge) (t : ℝ) =>
    Mixed.Hit G.A G.B (G.l e) (G.m e) N v t H r.lower r.upper ξ
  let good := fun (k : Fin (repeats m)) (G : TestGraph S q) =>
    ∀ t ∈ Icc (L k) (U k), ∀ e ∈ G.edges, P G e t
  refine Panel.blocks (C:=Z) roles pin good ?_ ?_ (fun _ z h => ⟨z,h⟩)
  · intro G g V bad
    exact Panel.lost w.spans (P:=P G) (cuts.first G _ _ _ _ _ _)
      (fun i _ e _ => (data G g).seen i e) V (subset_univ _) bad
  · intro k
    exact inside d seed ax.unit (S.flat ax.unit l) uv w k (fun G g => data G g.1)
      (fun _ g => g.1.2) (fun _ g => g.2) cuts


structure Family (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C c η : ℝ) where
  δ : ℝ
  pos : 0 < δ
  small : δ ≤ η
  K : ℝ
  b : ℕ
  l : ℕ
  cover : ∀ (u : ℕ) (S : Sample E) (N : E), Axis S N C → Away S N c →
    ∀ B : Series S S.d b K,
      Count.Sparse univ (fun x y => (Tiny S δ x ∧ Huge S η y) ∧ B.record x y) u l

def Family.atQ (f : Family E C c η) (q : ℕ) : MixedTest E q C c η :=
  ⟨f.δ,f.pos,f.small,f.K,f.b,f.l,fun S N ax w _ B =>
    (f.cover q S N ax w B).grow (Nat.le_mul_of_pos_right _ (Budget.levels_pos S.n))⟩

theorem stages [ProperSpace E] (seed : Frame E) (cuts : Mixed.Cuts E q m D)
    (big : 201 ≤ C) (pc : 0 < c) (low : c ≤ 1/100) (pos : 0 < η) (high : η ≤ 1/4) :
    Nonempty (Family E C c η) := by
  obtain ⟨r⟩ := Ratios.exists_of big pc low pos high
  obtain ⟨J,μ,σ,a,u,p,prec⟩ := precision r.lower_pos
    (by linarith only [r.upper_bd] : 1 ≤ r.upper) (repeats (defects q D))
  obtain ⟨ξ,px,ux,fine⟩ := r.fine p
  obtain ⟨R,sep⟩ := separation r px
  obtain ⟨b,code,close⟩ := Exponent.mesh E 1 (half_pos px)
  let γ := Fin b × Fin b × Fin b
  let size := Fintype.card γ*(repeats m+1)+1
  let cost := 16*(Fintype.card γ^size*Display.cost (repeats m * repeats (defects q D)))
  refine ⟨r.δ,r.pd,r.sd,2*R*C/c,size,cost,?_⟩
  intro u S N A w B
  let Y := Mixed.radial A w pc (by linarith only [sep.two] : 0 < 2*R) B
  exact Common.coded Y (Mixed.tag S N code) (F:=fun x y => Tiny S r.δ x ∧ Huge S η y)
    (n:=repeats m+1) (Nat.lt_succ_self _)
    (fun _ _ _ _ _ roles info z =>
      band seed cuts (prec ξ px.le ux) sep close roles A w fine info z)


end Arc

end Voronoi.Log
