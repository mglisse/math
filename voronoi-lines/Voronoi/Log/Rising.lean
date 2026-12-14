import Voronoi.Log.Climb

/-!
# Cylindrical path codes preserving monotonicity of the first coordinate
-/

namespace Voronoi.Log

open Finset
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
open Set Polynomial RealAlgebra RealAlgebra.Context

variable {A W R : Type*} [CommRing R] [TopologicalSpace W]
variable {D : Context A W R} {f : W → ℝ} {s : Finset R[X]} {x y : ℝ}

structure Rising (D : Context A W R) (f : W → ℝ) : Prop where
  basic : D.Paths
  finite : ∀ U : Finset R, ∃ n : ℕ, 1 ≤ n ∧ ∀ a : A, ∃ tag : W → Fin n, ∀ x y,
    tag x = tag y → f x ≤ f y → Climb {z | Agrees U (D.read a x) (D.read a z)} f x y

namespace Rising

theorem first (A : Type*) : Rising (line A) id := by
  refine ⟨line_paths A,?_⟩
  intro s
  obtain ⟨n,pos,c,g⟩ := tags (enrich s)
  refine ⟨n,pos,fun a => ⟨fun x => c ((line A).read a x),?_⟩⟩
  intro x y e le
  have h := g _ _ e
  exact (Climb.line le).mono fun _ m =>
    (convex_signs (enrich_closed s) h m).mono (enrich_contains s)

theorem vertical (D : Context A W R) (f : W → ℝ) (a : A) (w : W)
    (h : Agrees (enrich s) (D.next.read a (w,x)) (D.next.read a (w,y))) :
    Climb {z | Agrees s (D.next.read a (w,x)) (D.next.read a z)} (f ∘ Prod.fst) (w,x) (w,y) := by
  obtain ⟨p,hp⟩ := joined x y
  refine ⟨p.map (f:=fun t => (w,t)) (continuous_const.prodMk continuous_id),
    fun t => ?_,fun _ _ _ => le_rfl⟩
  exact (convex_signs (enrich_closed s) h (hp t)).mono (enrich_contains _)

theorem lift (p : Rising D f) (a : A) {r w : W}
    (j : Climb {z | Agrees (tests (enrich s)) (D.read a r) (D.read a z)} f r w)
    (eq : Agrees (enrich s) (D.next.read a (r,x)) (D.next.read a (w,y))) :
    Climb {z | Agrees s (D.next.read a (r,x)) (D.next.read a z)} (f ∘ Prod.fst) (r,x) (w,y) := by
  let V := {z | Agrees (tests (enrich s)) (D.read a r) (D.read a z)}
  obtain ⟨Y,cont,h⟩ := select (s:=enrich s) (σ:=D.read a r) (p.basic.cont a V) (fun i hi => hi) x
  have link : Climb {z | Agrees s (D.next.read a (r,x)) (D.next.read a z)}
      (f ∘ Prod.fst) (r,Y r) (w,Y w) :=
    j.map (continuousOn_id.prodMk cont) (fun u m => (h u m).mono (enrich_contains _))
      (fun _ _ => rfl)
  have left := vertical D f a r (s:=s) (x:=x) (y:=Y r) (h r j.source_mem)
  have right := vertical D f a w (s:=s) (x:=Y w) (y:=y) ((h w j.target_mem).symm.trans eq)
  exact (left.trans link).trans (right.mono fun _ hz =>
    ((h w j.target_mem).mono (enrich_contains s)).trans hz)

theorem next (p : Rising D f) : Rising D.next (f ∘ Prod.fst) := by
  refine ⟨p.basic.next,?_⟩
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
  rintro ⟨r,x⟩ ⟨w,y⟩ eq le
  obtain ⟨m,e⟩ := Prod.mk.inj ((Fintype.equivFin B).injective eq)
  exact p.lift a (f _ _ m le) (d _ _ e)

theorem bound (p : Rising D f) {P : A → W → Prop} (d : D.formula P) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ a : A, ∃ tag : W → Fin n,
      ∀ x y, P a x → tag x = tag y → f x ≤ f y → Climb {z | P a z} f x y := by
  obtain ⟨U,q⟩ := d
  obtain ⟨n,pos,h⟩ := p.finite U
  refine ⟨n,pos,?_⟩
  intro a
  obtain ⟨t,g⟩ := h a
  exact ⟨t,fun x y hx eq le => (g _ _ eq le).mono fun z hz => (q a x z hz).mp hx⟩

end Rising

end Voronoi.Log
