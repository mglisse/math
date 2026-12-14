import Voronoi.Rate.Angle
import Voronoi.Rate.Sides

/-!
# Polynomial step count for the angular and lifted tests
-/

namespace Voronoi.Rate

open RealAlgebra Polynomial Finset Filter Set
open scoped Classical Topology

variable {I J R S : Type*} [CommRing R] [CommRing S]
variable {A B : Type 1} {W : Type} [TopologicalSpace W]
variable {n m k : ℕ} {a b c d t x y z : ℝ}


open Exponent Exponent.Nearest Exponent.Count
open scoped Classical

variable {q l b j : ℕ} {S : Sample R3} {G : TestGraph S q} {N : R3}
variable {K H p ξ C η δ M R : ℝ} {D : ℕ → ℕ}

structure PolarCosts where
  test : ∀ q : ℕ, Polar.Test R3 q
  steps : Poly (fun q => (test q).b)
  codes : Expo (fun q => (test q).l)
  gap : ∀ q, (test q).K = (test 0).K
  fixed : ∀ q, (test q).δ = (test 0).δ

theorem PolarCosts.width (p : PolarCosts) (q : ℕ) : (p.test q).width = (p.test 0).width := by
  rw [Polar.Test.width,Polar.Test.width,p.fixed q]

open Exponent.Angular Exponent.Nearest.Polar

theorem polar_stage : Nonempty PolarCosts := by
  obtain ⟨B,k,v⟩ := angle_cost
  choose d mdeg cuts using v
  obtain ⟨K,M,u,v,e,p,g⟩ := Angular.tune (d 0).factor (d 0).enough
  have fact (q) : (d q).factor = (d 0).factor := by
    rw [Decomposition.factor,Decomposition.factor,mdeg q,mdeg 0]
  let P (q) : Parameters R3 q :=
    ⟨d q,min e (1/1000),min_le_right _ _,K,M,u,v,by
      rw [fact]
      exact g _ (lt_min p (by norm_num)) (min_le_left _ _)⟩
  have size : Poly fun q => (P q).d.count := by
    change Poly fun q => (9*q+6)^2*((d q).numCuts+2)+1
    simp_rw [cuts]
    exact ((Poly.size.pow 2).mul (((Poly.size.add (Poly.const 2)).pow k).add
      (Poly.const 2))).add (Poly.const 1)
  obtain ⟨m,h,w⟩ := frames Forward.f (P 0).pos
  let b (q) := Fintype.card (Fin m × Bool)*(P q).d.count+1
  have s : Poly b := ((Poly.const _).mul size).add (Poly.const _)
  have f (q) : (P q).G = (P 0).G := by
    change 200*((↑(d q).m:ℝ)*(d q).m+16)+4/(P q).δ =
      200*((↑(d 0).m:ℝ)*(d 0).m+16)+4/(P 0).δ
    rw [mdeg q,mdeg 0]
    rfl
  refine ⟨fun q => ⟨(P q).δ,(P q).pos,by linarith only [(P q).small],(P q).G,
    (P q).large,b q,16*enough m (b q),Nat.succ_pos _,?_⟩,s,
    (Expo.const _).mul ((Expo.const _).pow s),f,fun _ => rfl⟩
  intro S N unit a c pos valid gap
  let p := P q
  let A := Across S N p.δ a c
  by_cases some : ∃ x y, A x y
  case neg => exact Sparse.empty fun x y e => some ⟨x,y,e⟩
  obtain ⟨i,j,e⟩ := some
  have I : Intervals p a c := by
    refine ⟨pos,valid,?_,gap⟩
    intro t
    obtain ⟨_,u,v⟩ := e t
    exact v.1.trans u.cap
  have diff ⦃x y⦄ (e : A x y) : S.color x ≠ S.color y := by
    obtain ⟨_,u,_⟩ := e ⟨0,Nat.succ_pos _⟩
    exact u.hit.ne_color
  obtain ⟨g,near⟩ := w N unit
  refine by_rank (S:=S) (fun x => ‖(S.L x).p‖) diff ?_
  intro T r s roles inc sorted
  refine coded p I roles sorted unit ?_ g h near (Nat.lt_succ_self _)
  intro x y z t
  rcases inc z with v|v
  · exact v t
  · obtain ⟨i,u,v⟩ := v t
    exact ⟨i,u.symm,v⟩

theorem Poly.lifted (h : Poly D) : Poly (fun q => LiftedSlice.length q (D q)) :=
  ((Poly.const 4).mul (((Poly.size.mul Poly.size).mul
    (h.mono (g:=fun q => D q-1) (fun _ => Nat.sub_le _ _))).add (Poly.const 1))).add (Poly.const 1)

theorem Poly.liftedCost (h : Poly D) : Expo (fun q => LiftedSlice.cost (D q)) :=
  (Expo.const 16).mul ((Expo.const 4).pow h)

theorem lifted : ∃ D : ℕ → ℕ, Poly D ∧ ∀ q, LiftedSlice.Uniform R3 q (D q) := by
  obtain ⟨k,c⟩ := lifted_cost
  exact ⟨_,(Poly.size.add (Poly.const 2)).pow k,c⟩

end Voronoi.Rate
