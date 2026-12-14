import Voronoi.Exponent.MixedGraph
import Voronoi.Log.Common

/-!
# Common parameters determined by any fixed maximizing edge
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {χ : Option ℕ}
variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
open Set Nearest Local Height Mixed
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {G : TestGraph S q} {Z : TestGraph S q → Prop}
variable {u : Units E} {N v e₁ e₂ : E} {c K J H P ξ μ σ C η R : ℝ}
variable {x y : S.label} {D : ℕ} {a : ℕ → ℝ} {r : Mixed.Ratios C c η}

namespace Arc

/-- Only the reference line and the prescribed accuracy enter the choice. -/
noncomputable def direction (N : E) (ξ : ℝ) (a : Site E) :=
  if e : ∃ w, ‖w‖ = 1 ∧ z N w = 0 ∧ ‖Height.h N a.u-w‖ ≤ ξ/2
  then Classical.choose e else 0

theorem choose {t : ℝ} {α : Type} {A : α → Site E} (g : Cluster A ξ) (i : α)
    (unit : ‖N‖ = 1) (p : 0 < ξ) (tiny : ξ ≤ 1/4) (pt : 0 < t)
    (ph : 0 < H) (cap : H/t ≤ ξ) (tilt : |rate N t H (A i)| ≤ ξ) :
    let e := direction N ξ (A i)
    ‖e‖ = 1 ∧ z N e = 0 ∧ ∀ j, ‖Height.h N (A j).u-e‖ ≤ ξ := by
  have ex := projected unit p tiny pt ph cap tilt
  unfold direction
  rw [dif_pos ex]
  obtain ⟨ue,flat,bd⟩ := Classical.choose_spec ex
  refine ⟨ue,flat,?_⟩
  intro j
  have a := (h_bound unit _).trans (g j i)
  rw [map_sub] at a
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Height.h N (A i).u) _).trans
    (by linarith only [a,bd])

/-- The measured part of a role. Distinctness of feet is needed
only when using the measurements to order actual strict wins. -/
structure Tracking (N : E) (A : α → Site E) (e : E) (P H K ξ : ℝ) (T : Set ℝ) : Prop where
  unit : ‖e‖ = 1
  hor : z N e = 0
  size : ∀ i, |offset N H P (A i)| ≤ K
  param : ∀ t ∈ T, ∀ i, Nearby N e (A i) t H ξ

theorem Tracking.subset {A : α → Site E} {T T' : Set ℝ}
    (f : Tracking N A v P H K ξ T) (sub : T' ⊆ T) :
    Tracking N A v P H K ξ T' :=
  ⟨f.unit,f.hor,f.size,fun t ht => f.param t (sub ht)⟩

theorem Tracking.family {A : α → Site E} {T : Set ℝ} (f : Tracking N A v P H K ξ T)
    (distinct : ∀ i j, i ≠ j → ∀ X, (A i).foot X ≠ (A j).foot X) :
    Mixed.Family N A v P H K ξ T :=
  ⟨f.unit,f.hor,f.size,f.param,distinct⟩

theorem families (d : Mixed.Context G N r ξ) (e : G.edge)
    (peak : ∀ f, difference N G f ≤ difference N G e)
    (s : Separation r ξ R) (cl : Cluster G.A ξ) (cr : Cluster G.B ξ)
    (hits : ∀ e, ∃ i, S.Hit i (G.x e) (G.y e) ∧ Interior G N ξ R (S.rad N i)) :
    let H := difference N G e
    let P := top N G e
    let u := direction N ξ (G.A (G.l e))
    let v := direction N ξ (G.B (G.m e))
    Comparable G N r H P ∧
      (∀ t, Interior G N ξ R t → H/t ≤ ξ) ∧
      (∀ t, Interior G N ξ R t → |P|/t ≤ ξ) ∧
      Tracking N G.A u P H r.upper ξ {t | Interior G N ξ R t} ∧
      Tracking N G.B v P H r.upper ξ {t | Interior G N ξ R t} := by
  let H := difference N G e
  have max : ∀ f, difference N G f ≤ H := peak
  obtain ⟨i,h,w⟩ := hits e
  have mark : Marked G N ξ e i := ⟨h,w.short d.fine.pos⟩
  have pos := d.gap_pos mark
  have tilt := d.rates s w pos max
  have cap := (d.first w e).1
  let u := direction N ξ (G.A (G.l e))
  let v := direction N ξ (G.B (G.m e))
  obtain ⟨uu,hu,cu⟩ := choose cl (G.l e) d.axis.unit d.fine.pos d.fine.tiny w.pt pos cap
    (tilt.1 _)
  obtain ⟨uv,hv,cv⟩ := choose cr (G.m e) d.axis.unit d.fine.pos d.fine.tiny w.pt pos cap
    (tilt.2 _)
  have bd (t) (wt : Interior G N ξ R t) :
      (∀ x, Nearby N u (G.A x) t H ξ) ∧ (∀ y, Nearby N v (G.B y) t H ξ) := by
    have q := d.rates s wt pos max
    have h := wt.short d.fine.pos
    exact ⟨fun x => ⟨uu,(div_le_iff₀ wt.pt).mpr (h.1 x),q.1 x,cu x⟩,
      fun y => ⟨uv,(div_le_iff₀ wt.pt).mpr (h.2 y),q.2 y,cv y⟩⟩
  have comp : Comparable G N r H (top N G e) := by
    refine d.compare mark (bd _ w).2 max ?_
    intro f
    obtain ⟨j,hj,b⟩ := hits f
    exact ⟨j,hj,b.short d.fine.pos⟩
  exact ⟨comp,fun _ a => (d.first a e).1,fun _ a => (d.first a e).2,
    ⟨uu,hu,comp.small,fun _ a => (bd _ a).1⟩,
    ⟨uv,hv,comp.large,fun _ a => (bd _ a).2⟩⟩

variable {b n : ℕ} {code : E → Fin b}
variable {A : Series S (S.rad N) (n+1+2) (2*R)} {L U : Fin (n+1) → ℝ}

structure Slices (G : TestGraph S q) (N v e₁ e₂ : E) (H P : ℝ)
    (r : Mixed.Ratios C c η) (ξ : ℝ) (L U : Fin (n+1) → ℝ) : Prop where
  comp : Comparable G N r H P
  cap : ∀ i, H/L i ≤ ξ
  shift : ∀ i, |P|/L i ≤ ξ
  left : ∀ i, Tracking N G.A e₁ P H r.upper ξ (Icc (L i) (U i))
  right : ∀ i, Tracking N G.B e₂ P H r.upper ξ (Icc (L i) (U i))
  seen : ∀ i, ∀ e, ∃ W, S.Hit W (G.x e) (G.y e) ∧ S.rad N W ∈ Icc (L i) (U i) ∧
    Mixed.Polar N (S.X W) (S.T N W) (S.rad N W) H (H*S.Z N W/S.rad N W^2) ∧
    ‖S.T N W-v‖ ≤ ξ ∧ 2*r.lower ≤ H*S.Z N W/S.rad N W^2 ∧ H*S.Z N W/S.rad N W^2 ≤ r.upper/2

theorem slices (d : Mixed.Context G N r ξ) (sep : Separation r ξ R)
    (close : Mesh code ξ) (w : Series.Windows A 2 R L U)
    (pin : Has G x y) (peak : ∀ f, difference N G f ≤ gap N (S.L x) (S.L y))
    (uv : ‖v‖ = 1) (z : Series.Choices A G (tag S N code))
    (tagged : ∀ k f, code (S.T N (z.take k f)) = code v) :
    Slices G N v (direction N ξ (S.L x)) (direction N ξ (S.L y)) (gap N (S.L x) (S.L y))
      (Height.z N (S.L x).p) r ξ L U := by
  have region (k) (t) (ht : t ∈ Icc (L k) (U k)) : Interior G N ξ R t := by
    refine d.interior sep ((w.pos k).trans_le ht.1)
      (fun e => ⟨_,z.hit 0 e,(w.past _ _ (z.inside 0 e)).trans ht.1⟩) ?_
    intro e
    have pr := (by linarith only [sep.two] : 0 ≤ R)
    exact ⟨_,z.hit (Fin.last (n+1+1)) e,
      (mul_le_mul_of_nonneg_left ht.2 pr).trans (w.future _ _ (z.inside _ _))⟩
  have inside (k) (e) := w.within k _ (z.inside (Series.middle k) e)
  have cl : Cluster G.A ξ := by
    intro x y
    obtain ⟨e,rfl⟩ := G.usedL x
    obtain ⟨f,rfl⟩ := G.usedL y
    exact (close _ _ (G.A _).unit.le (G.A _).unit.le
      (congrArg Prod.fst (z.same 0 e 0 f))).le
  have cr : Cluster G.B ξ := by
    intro x y
    obtain ⟨e,rfl⟩ := G.usedR x
    obtain ⟨f,rfl⟩ := G.usedR y
    exact (close _ _ (G.B _).unit.le (G.B _).unit.le
      (congrArg (fun t => t.2.1) (z.same 0 e 0 f))).le
  obtain ⟨e,rfl,rfl⟩ := pin
  obtain ⟨comp,cap,shift,left,right⟩ := families d e peak sep cl cr
    (fun e => ⟨_,z.hit (Series.middle 0) e,region _ _ (inside _ _)⟩)
  have first (k) : Interior G N ξ R (L k) :=
    region _ _ ⟨le_rfl,by linarith only [w.pos k,w.long k]⟩
  refine ⟨comp,fun i => cap _ (first i),fun i => shift _ (first i),
    fun i => left.subset (fun _ ht => region i _ ht),
    fun i => right.subset (fun _ ht => region i _ ht),?_⟩
  intro k f
  have h := z.hit (Series.middle k) f
  have a := (close _ _ (d.away.unit r.pc h.mem).le uv.le (tagged _ f)).le
  exact ⟨_,h,inside k f,d.polar h.mem comp.pos,a.trans (by linarith only [d.fine.pos]),
    d.heights comp ⟨h,(region _ _ (inside k f)).short d.fine.pos⟩⟩

end Arc

end Voronoi.Log
