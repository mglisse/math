import Voronoi.Rate.Chart

/-!
# Cost comparisons for the near-axis test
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

open Exponent.NearFoot

theorem comparable_all (pe : 0 < η) :
    ∃ α₀ θ₀ : ℝ, 0 < α₀ ∧ 0 < θ₀ ∧ ∀ {α θ ζ}, α ≤ α₀ → θ ≤ θ₀ → ζ ≤ 1/2 →
      ∃ (K : ℝ) (n l : ℕ → ℕ), Poly n ∧ Expo l ∧ ∀ q, Comparable R3 q (n q) (l q) η α θ ζ K := by
  obtain ⟨ε,ep,es,c⟩ := close_all (by norm_num : (1:ℝ) ≤ 4) (by norm_num : (0:ℝ) < 1)
  obtain ⟨B,R,f⟩ := wide ep es
  have p := f.pb
  have pr : 0 < R := by linarith only [f.far]
  have px := f.pos
  let C := max 10 (max (10/η) (max (8*R) (5*R^2)))
  have big : 10 ≤ C := le_max_left _ _
  have g : max (10/η) (max (8*R) (5*R^2)) ≤ C := le_max_right _ _
  have z := (le_max_right _ _).trans g
  obtain ⟨J,n,l,_,pn,pl,rule⟩ := chart_rule (show 1 ≤ 4*C by linarith only [big])
  obtain ⟨m,code,close⟩ := mesh R3 1 (by positivity : 0 < ε/4)
  let K := max 2 (max (2*(6+3000/η)*J) (64/ε^2))
  have large : 2 ≤ K := le_max_left _ _
  have k : max (2*(6+3000/η)*J) (64/ε^2) ≤ K := le_max_right _ _
  have h : 64 ≤ ε^2*K := by
    rw [mul_comm]
    exact (div_le_iff₀ (sq_pos_of_pos px)).mp ((le_max_right _ _).trans k)
  refine ⟨η/(1000*R),min (1/8) (min (η/240) (η/(10*B))),by positivity,by positivity,?_⟩
  intro α θ ζ a t small
  obtain ⟨cap,hi,lo⟩ := (le_min_iff.mp t).imp_right le_min_iff.mp
  have e : 240*θ ≤ η := by linarith only [hi]
  obtain ⟨j,gc⟩ := annular_cost
  have b := ((Poly.const (Fintype.card (Fin m))).mul
    ((second_size j).tallCount.add (Poly.const 1))).add (Poly.const 1)
  have length := ((Poly.const 2).mul ((pn.add (Poly.const 1)).add b)).add (Poly.const 1)
  refine ⟨K,_,_,length,((Expo.const 2).pow length).mul (pl.add (b.price (Fin m))),?_⟩
  intro q
  have v := bounded_rows (α:=α) (R:=R) pe
    (by linarith only [(le_div_iff₀ (by positivity)).mp a]) cap e big
    ((le_max_left _ _).trans g) ((le_max_left _ _).trans z) ((le_max_right _ _).trans z)
    (rule q) large ((le_max_left _ _).trans k)
  have w := wide_rows (α:=α) Forward.f (c q _ (gc q)) f pe e
    (by linarith only [(le_div_iff₀ (by positivity)).mp lo]) h code close (Nat.lt_succ_self _)
  exact range_split small v w (by linarith only [large])

theorem side_all :
    ∃ η ζ θ₀ : ℝ, 0 < η ∧ 0 < ζ ∧ ζ ≤ 1/2 ∧ 0 < θ₀ ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∃ (K : ℝ) (n l : ℕ → ℕ),
      Poly n ∧ Expo l ∧ ∀ q, Disparate R3 q (n q) (l q) η θ ζ K := by
  obtain ⟨D,cuts⟩ := annular_cost
  obtain ⟨η,ζ,θ₀,ep,zp,sz,pt,g⟩ := side_uniform Forward.f (cuts 0)
  refine ⟨η,ζ,θ₀,ep,zp,sz,pt,?_⟩
  intro θ p cap
  obtain ⟨n,l,K,t⟩ := g θ p cap
  exact ⟨K,_,_,Poly.const n,Expo.const l,t⟩

end Voronoi.Rate
