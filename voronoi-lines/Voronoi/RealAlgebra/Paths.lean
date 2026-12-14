import Voronoi.RealAlgebra.Line

/-!
# Uniform bounds on the number of path components

A path on the base lifts by continuous selection. Convexity of
derivative signs joins the ends vertically to the prescribed points.
-/

namespace Voronoi.RealAlgebra

open Polynomial Finset Filter Set
open scoped Classical Topology

variable {R : Type*} [CommRing R] {p q : R[X]} {s t : Finset R[X]}
variable {σ τ : R →+* ℝ} {a b c d x y z u v : ℝ} {n m : ℕ}

noncomputable def code (U : Finset R) (σ : R →+* ℝ) :=
  Fintype.equivFin (U → Bool × Bool) (fun p => (decide (0 < σ p),decide (σ p < 0)))

theorem code_eq {U : Finset R} (e : code U σ = code U τ) : Agrees U σ τ := by
  intro p hp
  have g := congrFun ((Fintype.equivFin (U → Bool × Bool)).injective e) ⟨p,hp⟩
  have h : (0 < σ p ↔ 0 < τ p) ∧ (σ p < 0 ↔ τ p < 0) := by simpa only [Prod.mk.injEq,decide_eq_decide] using
    (show (decide (0 < σ p),decide (σ p < 0)) = (decide (0 < τ p),decide (τ p < 0)) from g)
  exact ⟨h.1,h.2⟩

theorem tags (U : Finset R) : ∃ n : ℕ, 1 ≤ n ∧ ∃ t : (R →+* ℝ) → Fin n,
    ∀ x y, t x = t y → Agrees U x y :=
  ⟨Fintype.card (U → Bool × Bool),Fintype.card_pos,code U,fun _ _ h => code_eq h⟩

theorem joined (a b : ℝ) : JoinedIn (Set.uIcc a b) a b :=
  ((convex_uIcc a b).isPathConnected ⟨a,Set.left_mem_uIcc⟩).joinedIn _ Set.left_mem_uIcc _
    Set.right_mem_uIcc

namespace Context

variable {A W : Type*} [TopologicalSpace W]
variable {D : Context A W R}

structure Paths (D : Context A W R) : Prop where
  cont : ∀ a (V : Set W), Varies V (D.read a)
  finite : ∀ U : Finset R, ∃ n : ℕ, 1 ≤ n ∧ ∀ a : A, ∃ tag : W → Fin n, ∀ x y,
    tag x = tag y → JoinedIn {z | Agrees U (D.read a x) (D.read a z)} x y

theorem line_paths (A : Type*) : (line A).Paths := by
  refine ⟨varies_line,?_⟩
  intro s
  obtain ⟨n,pos,c,g⟩ := tags (enrich s)
  refine ⟨n,pos,fun a => ⟨fun x => c ((line A).read a x),?_⟩⟩
  intro x y e
  have h := g _ _ e
  exact (joined x y).mono fun _ m =>
    (convex_signs (enrich_closed s) h m).mono (enrich_contains s)

theorem vertical (D : Context A W R) (a : A) (w : W)
    (h : Agrees (enrich s) (D.next.read a (w,x)) (D.next.read a (w,y))) :
    JoinedIn {z | Agrees s (D.next.read a (w,x)) (D.next.read a z)} (w,x) (w,y) := by
  have j := (joined x y).map (f:=fun t => (w,t)) (continuous_const.prodMk continuous_id)
  refine j.mono ?_
  rintro _ ⟨u,m,rfl⟩
  exact (convex_signs (enrich_closed s) h m).mono (enrich_contains _)

theorem Paths.lift (p : D.Paths) (a : A) {r w : W}
    (j : JoinedIn {z | Agrees (tests (enrich s)) (D.read a r) (D.read a z)} r w)
    (eq : Agrees (enrich s) (D.next.read a (r,x)) (D.next.read a (w,y))) :
    JoinedIn {z | Agrees s (D.next.read a (r,x)) (D.next.read a z)} (r,x) (w,y) := by
  let V := {z | Agrees (tests (enrich s)) (D.read a r) (D.read a z)}
  obtain ⟨Y,cont,h⟩ := select (s:=enrich s) (σ:=D.read a r) (p.cont a V) (fun i hi => hi) x
  have curve := j.map_continuousOn (continuousOn_id.prodMk cont)
  have link : JoinedIn {z | Agrees s (D.next.read a (r,x)) (D.next.read a z)}
      (r,Y r) (w,Y w) := by
    refine curve.mono ?_
    rintro _ ⟨u,m,rfl⟩
    exact (h u m).mono (enrich_contains _)
  have left := D.vertical a r (s:=s) (x:=x) (y:=Y r) (h r j.source_mem)
  have right := D.vertical a w (s:=s) (x:=y) (y:=Y w) (eq.symm.trans (h w j.target_mem))
  exact (left.trans link).trans (right.symm.mono fun _ hz =>
    (eq.mono (enrich_contains s)).trans hz)

theorem Paths.next (p : D.Paths) : D.next.Paths := by
  constructor
  · intro a V q w hw
    exact up_tendsto
      (fun r => ((p.cont a Set.univ r).comp continuous_fst.continuousOn
        (Set.mapsTo_univ _ _ ) w hw).tendsto)
      (continuous_snd.continuousWithinAt.tendsto) q
  intro s
  obtain ⟨n,pos,h⟩ := p.finite (tests (enrich s))
  obtain ⟨m,pm,c,d⟩ := tags (enrich s)
  let B := Fin n × Fin m
  letI : Nonempty (Fin n) := ⟨⟨0,pos⟩⟩
  letI : Nonempty (Fin m) := ⟨⟨0,pm⟩⟩
  refine ⟨Fintype.card B,Fintype.card_pos,?_⟩
  intro a
  obtain ⟨tag,f⟩ := h a
  refine ⟨fun x => Fintype.equivFin B (tag x.1,c (D.next.read a x)),?_⟩
  rintro ⟨r,x⟩ ⟨w,y⟩ eq
  obtain ⟨m,e⟩ := Prod.mk.inj ((Fintype.equivFin B).injective eq)
  exact p.lift a (f _ _ m) (d _ _ e)

theorem Paths.bound (p : D.Paths) {P : A → W → Prop} (d : D.formula P) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ a : A, ∃ tag : W → Fin n,
      ∀ x y, P a x → tag x = tag y → JoinedIn {z | P a z} x y := by
  obtain ⟨U,q⟩ := d
  obtain ⟨n,pos,h⟩ := p.finite U
  refine ⟨n,pos,?_⟩
  intro a
  obtain ⟨t,g⟩ := h a
  exact ⟨t,fun x y hx eq => (g _ _ eq).mono fun z hz => (q a x z hz).mp hx⟩

end Context

end Voronoi.RealAlgebra
