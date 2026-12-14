import Voronoi.Exponent.TallDecomposition

/-!
# Uniform cuts for polar coordinates of a mixed edge
-/

namespace Voronoi.RealAlgebra.Context

open Exponent Set Finset
open scoped Classical

variable {A W R : Type*} [CommRing R] {D : Context A W R}
variable {X Y : A → W → R3} {f g : A → W → ℝ} {F G : A → W → Prop}
variable {n m q l : ℕ}

theorem vector.unit (p : D.vector X) : D.formula (fun a w => ‖X a w‖ = 1) := by
  refine ((p.norm_le (D.scalar_real 1)).and (p.le_norm (D.scalar_real 1))).congr ?_
  exact fun _ _ => le_antisymm_iff.symm

theorem vector.polar (p : D.vector X) (v : D.vector Y) (t : D.scalar f) (z : D.scalar g)
    (N : A → R3) (H : A → ℝ) :
    D.formula (fun a w => Mixed.Polar (N a) (X a w) (Y a w) (f a w) (H a) (g a w)) := by
  have axes := (p.horizontal N).eq (v.smul t)
  have height := (p.z N).eq (((t.pow 2).div H).mul z)
  refine ((D.fixed (fun a => ‖N a‖ = 1 ∧ 0 < H a)).and
    (v.unit.and (t.pos.and (axes.and height)))).congr ?_
  exact fun _ _ => ⟨fun ⟨⟨u,h⟩,d,m,x,y⟩ => ⟨u,d,m,h,x,y⟩,
    fun r => ⟨⟨r.unit,r.ph⟩,r.dir,r.pt,r.hor,r.height⟩⟩

structure Polar (n : ℕ) extends Sides n where
  N : R3
  v : R3
  H : ℝ
  c : ℝ
  K : ℝ
  ξ : ℝ

def Polar.has (p : Polar n) (t : ℝ) := Mixed.Hit p.A p.B p.i p.j p.N p.v t p.H p.c p.K p.ξ

theorem polar_hit (D : Context (Polar n) W R) {t : Polar n → W → ℝ}
    (st : D.scalar t) : D.formula (fun a w => a.has (t a w)) := by
  unfold Polar.has Mixed.Hit
  apply exists_space
  apply exists_space
  apply formula.exists_real
  let U := D.next.next.next
  let V := U.next.next.next.next
  have x := D.last_space.lift.lift.lift.lift
  have v := U.last_space.lift
  have z := U.next.next.next.last
  exact (x.polar v st.lift.lift.lift.lift.lift.lift.lift z Polar.N Polar.H).and
    (((v.sub (V.vector_const Polar.v)).norm_le (V.scalar_const Polar.ξ)).and
    (((V.scalar_const (fun a => 2*a.c)).le z).and
    ((z.le (V.scalar_const (fun a => a.K/2))).and (x.sides (fun a => a.toSides)))))

theorem mixed (q : ℕ) : ∃ m D, Mixed.Cuts R3 q m D := by
  obtain ⟨n,sep⟩ := separated q
  obtain ⟨m,h⟩ := few (P:=@Polar.has (9*q+6))
    (polar_hit (line (Polar (9*q+6))) (scalar_line _)) q
  refine ⟨m,n,?_,?_⟩
  · intro S G N v H c K ξ
    exact h G fun e => ⟨Sides.ofEdge G G.A G.B e,N,v,H,c,K,ξ⟩
  · intro S G u
    exact sep.at_scale _ _ _ _ le_rfl

end Voronoi.RealAlgebra.Context
