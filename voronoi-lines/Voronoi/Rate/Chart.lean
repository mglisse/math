import Voronoi.Rate.ArcCost

/-!
# Uniformity of the annular test in the query chart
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

open Exponent.Local
variable {γ : ℝ}

theorem close_all (big : 1 ≤ K) (pg : 0 < γ) :
    ∃ ε, 0 < ε ∧ ε ≤ 1 ∧ ∀ q D, AnnularCuts R3 q D → CloseTest R3 q (Tall.count q D) K γ ε := by
  obtain ⟨a,ξ,σ,px,_,_,_,δ,r,η,e,b⟩ := close_uniform 1 big pg
  have pr := b.list.pr (zero_lt_one.trans_le big)
  have pd := b.list.pd
  let ε := min ξ (min δ r)
  have p : 0 < ε := by unfold ε; positivity
  have x : ε ≤ ξ := min_le_left _ _
  have u : ε ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have y : ε ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε,p,x.trans b.list.tiny,fun q D cuts => ⟨p,x.trans b.list.tiny,?_⟩⟩
  intro S G s O T κ A w fine f v t dir unit margin axis bound align
  refine (w.grow u).order (fine.grow p x b.list.tiny y) b dir unit margin axis bound ?_
    cuts (Tall.many G D)
  intro i
  obtain ⟨v,h,close⟩ := align i
  exact ⟨v,h,close.trans x⟩

theorem far_all (big : 1 ≤ K) :
    ∃ ε, 0 < ε ∧ ε ≤ 1 ∧ ∀ q D, AnnularCuts R3 q D → FarTest R3 q (Tall.count q D) K ε := by
  obtain ⟨a,μ,σ,r,ξ,δ,η,e,d,b⟩ := budget_exists 1 big
  have pr := b.list.pr (zero_lt_one.trans_le big)
  have pd := b.list.pd
  have pm := b.pm
  let ε := min μ (min δ r)
  have p : 0 < ε := by unfold ε; positivity
  have x : ε ≤ μ := min_le_left _ _
  have u : ε ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have y : ε ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε,p,y.trans b.limit,fun q D cuts => ⟨p,y.trans b.limit,?_⟩⟩
  intro S G s O T κ A w fine Q P R U l t size perp unit
  exact (w.grow u).separated (fine.grow p (u.trans b.target) b.list.tiny y) Forward.f
    (l.grow x) (t.grow x) b cuts
    (lt_of_le_of_lt (Nat.add_le_add_left (by
      linarith only [Nat.zero_le (Fintype.card G.I * Fintype.card G.J)]) _) (Tall.many G D))
    size perp unit

theorem chart_all (big : 1 ≤ K) :
    ∃ μ, 0 < μ ∧ μ ≤ 1 ∧ ∀ q D, AnnularCuts R3 q D → ChartTest R3 q (Tall.count q D) K μ := by
  have pk := zero_lt_one.trans_le big
  obtain ⟨J,c⟩ := margin K pk (one_div_pos.mpr pk)
  obtain ⟨ε,ep,es,t⟩ := close_all (big.trans c.big) (show 0 < 1/(2*K^2) by positivity)
  obtain ⟨L,f⟩ := margin K pk (half_pos ep)
  obtain ⟨δ,dp,ds,u⟩ := far_all (big.trans f.big)
  obtain ⟨ξ,px,a⟩ := chart_precision K (pk.trans_le c.big) (half_pos ep)
    ((half_le_self ep.le).trans es)
  obtain ⟨η,py,b⟩ := chart_precision K (pk.trans_le f.big) dp ds
  have p := lt_min px py
  have ac := a p (min_le_left _ _)
  have af := b p (min_le_right _ _)
  refine ⟨_,p,af.cap.trans ds,fun q D cuts => ⟨p,af.cap.trans ds,?_⟩⟩
  have pn : 0 < Tall.count q D := Nat.succ_pos _
  intro S G s i T B κ A e w hit
  rcases le_total ‖s.P (S.grad s i (G.x e)-S.grad s i (G.y e))‖ (ε/2) with h|h
  · exact .inl (w.close Forward.f hit pn (t q D cuts) ac c h)
  · exact .inr (w.separated hit pn (u q D cuts) af f h)

theorem Poly.price {b : ℕ → ℕ} (h : Poly b) (A : Type) [Fintype A] :
    Expo (fun q => Series.price A (b q)) :=
  (Expo.const _).mul (((Expo.const _).pow h).mul (Expo.const _))

theorem chart_rule (big : 1 ≤ K) :
    ∃ (κ : ℝ) (n l : ℕ → ℕ), 0 < κ ∧ Poly n ∧ Expo l ∧
      ∀ q, ChartRule R3 q (n q) (l q) K κ := by
  obtain ⟨μ,p,s,t⟩ := chart_all big
  obtain ⟨m,c,h⟩ := mesh R3 K (half_pos p)
  obtain ⟨κ,d⟩ := spacing K p s
  obtain ⟨j,g⟩ := annular_cost
  have n := (((Poly.const (Fintype.card (Alphabet m))).mul
    ((second_size j).tallCount.add (Poly.const 1))).add (Poly.const 1))
  exact ⟨κ,_,_,d.positive,n,n.price (Alphabet m),fun q =>
    (t q _ (g q)).rule d (fun S s O B => chart_code S s O B big p c h)
      (Nat.lt_succ_self _)⟩

theorem one_chart (big : 1 ≤ K) : Fits (fun _ => OneChart K) := by
  obtain ⟨κ,n,l,p,h,e,g⟩ := chart_rule big
  let Single (S : Sample R3) := ∀ i ∈ S.M, ∀ j ∈ S.M, j = i
  have simple : Fits (fun _ => Single) := Fits.single fun _ _ t => t
  refine simple.spatial p h e ?_
  rintro q S ⟨s,B,h⟩
  refine ⟨S.Y s,?_,?_⟩
  · intro i hi A
    refine Sparse.grow ((g q).apply (s:=s) (B:=B) (h i hi).query A ?_)
      (Nat.le_mul_of_pos_right _ (Budget.levels_pos S.n))
    intro x y f k
    obtain ⟨j,hj,d⟩ := f.2 k
    rw [dist_eq_norm] at d
    have p := Sample.hit hj
    exact ⟨j,p,h _ p.mem,d⟩
  · intro i hi
    apply represents
    intro j hj a ha
    obtain ⟨ja,je⟩ := mem_fiber.mp hj
    obtain ⟨aa,ae⟩ := mem_fiber.mp ha
    apply S.center_inj aa ja
    have eq := congrArg s.physical (ae.trans je.symm)
    simpa only [Sample.Y,s.physical_chart] using eq

theorem bounded_terminal (big : 1 ≤ C) : Fits (fun _ => BoundedBand C) := by
  refine (one_chart (show 1 ≤ 405+2*C by linarith only [big])).normalize ?_
  rintro _ S ⟨a,D,p,w⟩
  refine S.represents_inUnits 0 p (LargeDiameter.standard Forward.f big ⟨a.1.scaled p,?_⟩
    (fun _ hi => normal_band p (w _ hi)))
  intro i hi
  rw [Sample.scaled_r,Sample.scaled_d,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (a.2 _ hi) p.le

theorem tall_heights (big : 1 ≤ K) : Fits (fun _ => Tall.AllHeights K) := by
  apply tall_stage
  refine (one_chart (show 1 ≤ 4*(4*K^2) by nlinarith only [big])).normalize ?_
  rintro _ S ⟨N,b,H,p,w⟩
  exact b.chart p w

end Voronoi.Rate
