import Voronoi.Rate.HeightCosts

/-!
# Height and diameter decisions near an axis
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

variable {γ : ℝ} {m l : ℕ → ℕ}

theorem Poly.flagCount (d : Poly D) (s : Poly m) :
    Poly (fun q => Flags.count (D q) (m q)) :=
  (d.mul (s.add (Poly.const 1))).add (Poly.const 1)

theorem Poly.flagCost (d : Poly D) (s : Poly m) (e : Expo l) :
    Expo (fun q => Flags.cost (D q) (m q) (l q)) :=
  ((s.expo.pow d).mul d.liftedCost).add (d.expo.mul e)

theorem near_height (P : PolarCosts) (big : 201 ≤ C) (large : 2*C ≤ H)
    (hcap : 2*C ≤ (P.test 0).δ*H)
    (tiny : c ≤ 1/100) (cut : 100*20100*γ ≤ 1)
    (next : Fits (fun _ => HeightBand C H c γ)) :
    Fits (fun _ S => ByAxis C H c S ∧ SomeSmall S γ) := by
  obtain ⟨D,pd,comp⟩ := lifted
  let p := P.test 0
  let K := max 20100 (2080*(3*C^2)^2/p.δ^2)
  have enough : 2080*(3*C^2)^2 ≤ p.δ^2*K :=
    (div_le_iff₀' (pow_pos p.pos 2)).mp (le_max_right _ _)
  obtain ⟨k,pk,step⟩ := Flags.length_exists p (by norm_num : (1:ℝ) < 9)
  have m := P.steps.mul (Poly.const k)
  refine next.bands (Magn.const K) (pd.lifted.flagCount m)
    (pd.lifted.flagCost m P.codes) ?_
  rintro q S ⟨⟨sm,N,a,near⟩,foot⟩
  have t := ByAxis.data (P.test q) a big sm large (by rw [P.fixed]; exact hcap)
    near tiny foot cut (le_max_left _ _) (by rw [P.fixed]; exact enough)
  exact ⟨S.Z N,fun _ hi => a.alt hi,fun A => Flags.whole A t Forward.f (comp q)
    le_rfl pk le_rfl (by rw [P.gap]; exact step),
    fun _ sub band => represents ⟨sm.sub sub,foot.sub sub,N,a.sub sub,near.sub sub,band⟩⟩

theorem near_diameter (pos : 0 < γ) (g : γ ≤ 201)
    (next : Fits (fun _ => DiameterBand C H)) :
    Fits (fun _ S => ByAxis C H c S ∧ AllLarge γ S) := by
  obtain ⟨D,pd,comp⟩ := lifted
  refine next.bands (Magn.const (201/γ)) pd.lifted pd.lifted.liftedCost ?_
  rintro q S ⟨⟨sm,N,a,_⟩,large⟩
  refine ⟨S.d,S.positive_d,?_,fun _ sub band =>
    represents ⟨⟨sm.sub sub,N,a.sub sub⟩,band⟩⟩
  intro A
  refine (A.progress Forward.f (comp q) le_rfl pos (by norm_num : (0:ℝ) < 201) g
    (by rw [mul_div_cancel₀ _ pos.ne']) ?_).grow (Nat.le_mul_of_pos_right _ (Budget.levels_pos _))
  intro x y g t
  obtain ⟨i,hi,m⟩ := g t
  exact ⟨i,hi,m,fun _ e => ⟨large _ m.mem _ (m.mem_of e),sm.1 _ m.mem _ (m.mem_of e)⟩⟩

theorem near_axis (P : PolarCosts) (big : 201 ≤ C) (large : 2*C ≤ H)
    (hcap : 2*C ≤ (P.test 0).δ*H)
    (tiny : c ≤ 1/100) (pos : 0 < γ) (cut : 100*20100*γ ≤ 1)
    (diam : Fits (fun _ => DiameterBand C H)) (ht : Fits (fun _ => HeightBand C H c γ)) :
    Fits (fun _ => ByAxis C H c) := by
  have one := near_height P big large hcap tiny cut ht
  have two := near_diameter (c:=c) pos (by linarith only [cut]) diam
  refine one.dichotomy two ?_
  rintro _ S ⟨sm,N,a,near⟩
  let P := fun i => ∃ x ∈ i, ‖S.Q i x‖ ≤ γ*S.d i
  let f := fun i => decide (P i)
  refine ⟨f,?_⟩
  intro i _
  have sub : (S.piece f i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have eq (j) (h : j ∈ (S.piece f i).M) : f j = f i := (mem_fiber.mp h).2
  have v : ByAxis C H c (S.piece f i) :=
    ⟨sm.sub sub,N,a.sub sub,near.sub sub⟩
  by_cases z : P i
  · exact .inl ⟨v,fun j hj => of_decide_eq_true ((eq j hj).trans (decide_eq_true z))⟩
  · refine .inr ⟨v,?_⟩
    intro j hj x hx
    have w : ¬ P j := of_decide_eq_false ((eq j hj).trans (decide_eq_false z))
    exact (lt_of_not_ge (fun e => w ⟨x,hx,e⟩)).le

end Voronoi.Rate
