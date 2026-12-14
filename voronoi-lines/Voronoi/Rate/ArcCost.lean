import Voronoi.Rate.Tolerance
import Voronoi.Rate.TallArc
import Voronoi.Rate.MixedArc
import Voronoi.Rate.Bands

/-!
# Budget for the two ordered stages using forward transfer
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

open Forward

theorem tall_stage (K : ℝ) (next : Fits (fun _ => Tall.Terminal K)) :
    Fits (fun _ => Tall.AllHeights K) := by
  obtain ⟨k,l,first⟩ := tall_shift
  obtain ⟨j,second⟩ := second_cost
  obtain ⟨ξ,ρ,px,pr,_,prec⟩ := tall_precision K (by norm_num : (0:ℝ) < 1/8)
  have size := (second_size j).tallCount
  have tol := Tolerance.power px pr size
  have acc := tol.div (by norm_num : (0:ℝ) < 4)
  obtain ⟨p,hp,u⟩ := acc.resolution K
  obtain ⟨M,R,hm,hr,v⟩ := tol.ratios K
  obtain ⟨b,hb,w⟩ := acc.grid K
  have nb := shift_size l
  refine next.bands (hm.room hr (hp.fixed_pow k)) nb (price hb nb) ?_
  rintro q S ⟨N,d⟩
  refine ⟨S.Z N,fun _ hi => d.pos hi,?_,fun _ h band => represents ⟨N,d.sub h,band⟩⟩
  intro B
  obtain ⟨tag,close⟩ := w q
  have a := code B (Nat.succ_pos _) (Tall.tag S N tag) (F:=fun _ _ => True) (q:=q)
    (fun _ _ z => tall_test d (first q) (second q) (prec _) (v q) (u q).1 (u q).2 close z)
  exact (a.mono (fun _ _ t => ⟨trivial,t⟩)).grow
    (Nat.le_mul_of_pos_right _ (Budget.levels_pos S.n))

structure MixedCosts (C c η : ℝ) where
  test : ∀ q : ℕ, MixedTest R3 q C c η
  steps : Poly (fun q => (test q).b)
  codes : Expo (fun q => (test q).l)
  gap : Magn (fun q => (test q).K)
  fixed : ∀ q, (test q).δ = (test 0).δ

theorem mixed_stage (big : 201 ≤ C) (pc : 0 < c) (low : c ≤ 1/100)
    (pos : 0 < η) (high : η ≤ 1/4) : Nonempty (MixedCosts C c η) := by
  obtain ⟨r⟩ := Mixed.Ratios.exists_of big pc low pos high
  obtain ⟨k,l,first⟩ := polar_shift
  obtain ⟨j,second⟩ := second_cost
  obtain ⟨ξ,ρ,px,pr,_,prec⟩ := mixed_precision r
  have size := (second_size j).mixCount
  have tol := Tolerance.power px pr size
  have acc := tol.div (by norm_num : (0:ℝ) < 2)
  obtain ⟨p,hp,u⟩ := acc.resolution 1
  obtain ⟨R,hr,v⟩ := tol.separation r
  obtain ⟨b,hb,w⟩ := acc.grid 1
  have nb := shift_size l
  have gap := (((Magn.const 2).room hr (hp.fixed_pow k)).mul (Magn.const C)).div_const c
  let γ (q) := Fin (b q) × Fin (b q) × Fin (b q)
  let length (q) := Forward.count q l+1+2
  refine ⟨fun q => ⟨r.δ,r.pd,r.sd,room 2 (R q) (p q^k)*C/c,length q,
    Series.price (γ q) (length q),?_⟩,nb,price hb nb,gap,fun _ => rfl⟩
  intro S N A t _ B
  have pp := (u q).1
  have pr : 0 < R q := by linarith only [(v q).two]
  have pos : 0 < p q := by linarith only [pp]
  let Y := Mixed.radial A t pc (show 0 < room 2 (R q) (p q^k) by unfold room; positivity) B
  obtain ⟨tag,close⟩ := w q
  obtain ⟨fine,J,μ,σ,a,budget⟩ := prec (Mixed.count q ((width q+2)^j))
  refine Sparse.grow ?_ (Nat.le_mul_of_pos_right _ (Budget.levels_pos S.n))
  refine code Y (Nat.succ_pos _) (Mixed.tag S N tag)
    (F:=fun x y => Tiny S r.δ x ∧ Huge S η y) ?_
  intro G e h
  have d : Mixed.Context G N r _ := ⟨A,t,fine,fun f => (e f).1,fun f => (e f).2⟩
  exact .inr (mixed_test d (first q) (second q) budget (v q) pp
    (by simpa only [one_mul] using (u q).2) close h)


end Voronoi.Rate
