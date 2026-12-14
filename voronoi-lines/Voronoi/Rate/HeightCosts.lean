import Voronoi.Rate.PolarCosts

/-!
# Uniform terminal test in height order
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

variable {α θ ζ γ : ℝ} {m l L : ℕ → ℕ}

theorem ready (P : PolarCosts) (pe : 0 < η) (pos : 0 < ζ) (cost : 2*α ≤ (P.test 0).δ)
    (hm : Poly m) (hl : Expo l) (hD : Poly D) (hL : Expo L)
    (low : ∀ q, Comparable R3 q (m q) (l q) η α θ ζ K)
    (high : ∀ q, Disparate R3 q (D q) (L q) η θ ζ K) :
    Fits (fun _ => Ready α θ) := by
  let p := P.test 0
  let κ := max K (max (24*p.K) (max (25/p.δ) (10000/(p.δ^2*ζ))))
  have g : K ≤ κ := le_max_left _ _
  have gr : 24*p.K ≤ κ := (le_max_left _ _).trans (le_max_right _ _)
  have pκ : 0 < κ := by linarith only [p.large,gr]
  have v : max (25/p.δ) (10000/(p.δ^2*ζ)) ≤ κ :=
    (le_max_right _ _).trans (le_max_right _ _)
  have y : 25 ≤ p.δ*κ := by
    linarith only [(div_le_iff₀ p.pos).mp ((le_max_left _ _).trans v)]
  have w : 10000 ≤ p.δ^2*κ*ζ := by
    linarith only [(div_le_iff₀ (mul_pos (sq_pos_of_pos p.pos) pos)).mp
      ((le_max_right _ _).trans v)]
  obtain ⟨R,pr,components⟩ := lifted
  have length : Poly (fun q => Cheap.length (P.test q) (R q)) := P.steps.add pr.lifted
  have b := ((Poly.const 2).mul length).add (Poly.const 1)
  have cheap := ((Expo.const 2).pow b).mul
    (P.codes.add (length.add (Poly.const 1)).liftedCost)
  have e := ((Expo.const 16).mul (hL.mul (((Expo.const 3).mul hl).add (Expo.const 2)))).add cheap
  let Single (S : Sample R3) := ∀ i ∈ S.M, ∀ j ∈ S.M, j = i
  have simple : Fits (fun _ => Single) := Fits.single fun _ _ t => t
  refine simple.spatial pκ ((hm.add hD).add b) e ?_
  rintro q S ⟨N,o,s⟩
  refine ⟨S.W N,?_,?_⟩
  · intro j _ A
    let u : Node S N := ⟨S.W N j,Height.right s.unit _,A.core,A.core_pos⟩
    refine NearFoot.split Forward.f (components q) (P.test q) pe pos (low q) (high q) s
      (by rw [P.fixed]; exact cost) g (by rw [P.gap]; exact gr)
      (by rw [P.fixed]; exact y) (by rw [P.fixed]; exact w)
      (Nat.lt_succ_self _) A (u:=u) ?_
    intro x y t
    obtain ⟨i,hi,d⟩ := t.1
    rw [dist_eq_norm] at d
    refine ⟨rfl,⟨i,Sample.hit hi,d⟩,?_⟩
    intro k
    obtain ⟨i,hi,d⟩ := t.2 k
    rw [dist_eq_norm] at d
    exact ⟨i,Sample.hit hi,d⟩
  · intro i _
    apply represents
    intro j hj k hk
    obtain ⟨ja,je⟩ := mem_fiber.mp hj
    obtain ⟨ka,ke⟩ := mem_fiber.mp hk
    exact S.center_inj ka ja (s.same ka ja (ke.trans je.symm))

def Heights :=
  ∀ C : ℝ, 201 ≤ C → ∃ c γ H₀ : ℝ, 0 < c ∧ c ≤ 1/100 ∧ 0 < γ ∧ 100*20100*γ ≤ 1 ∧
    ∀ H, H₀ ≤ H → Fits (fun _ => HeightBand C H c γ)

theorem prepare (pa : 0 < α) (small : α ≤ 1/100) (pt : 0 < θ) (cap : θ ≤ 1)
    (done : Fits (fun _ => Ready α θ)) : Heights := by
  let β := α/1000000
  have pb : 0 < β := by unfold β; positivity
  have tiny : β ≤ 1/1000 := by unfold β; linarith only [small]
  have cost : 64*β ≤ α := by unfold β; linarith only [pa]
  have empty : Fits (fun _ S => S.M = ∅) := by
    refine Fits.single fun _ _ e _ h => ?_
    simp [e] at h
  have step : Fits (fun _ => NearFoot.Root β θ) := by
    refine (empty.either done).mono ?_
    rintro _ S (t|⟨N,j,a⟩)
    · exact .inl t
    · exact .inr (a.prepare pb tiny cap Forward.f pa small cost)
  have init : Fits (fun _ => Start β θ) :=
    step.normalize fun _ _ s => anchor pb tiny cap s
  intro C big
  refine ⟨β,β,max (2*C) (4/θ),pb,by linarith only [tiny],pb,?_,?_⟩
  · unfold β
    linarith only [small]
  · intro H le
    have d := (div_le_iff₀ pt).mp ((le_max_right _ _).trans le)
    exact init.normalize fun _ _ s =>
      NearFoot.normalize big ((le_max_left _ _).trans le) (by linarith only [d]) s

theorem height_stage : Heights := by
  obtain ⟨P⟩ := polar_stage
  let p := P.test 0
  obtain ⟨η,ζ,θ₀,pe,pz,sz,pt,g⟩ := side_all
  obtain ⟨α₀,θ₁,pa,pu,f⟩ := comparable_all pe
  let α := min α₀ (min (1/100) (p.δ/2))
  let θ := min θ₀ (min θ₁ 1)
  have pd := p.pos
  have pos : 0 < α := by unfold α; positivity
  have ph : 0 < θ := by unfold θ; positivity
  have cap : α ≤ 1/100 := (min_le_right _ _).trans (min_le_left _ _)
  have cost : 2*α ≤ p.δ := by
    linarith only [show α ≤ p.δ/2 from (min_le_right _ _).trans (min_le_right _ _)]
  have b : θ ≤ θ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have tiny : θ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨K,n,l,hn,hl,low⟩ := f (show α ≤ α₀ from min_le_left _ _) b sz
  obtain ⟨J,r,t,hr,ht,high⟩ := g θ ph (min_le_left _ _)
  exact prepare pos cap ph tiny (ready P pe pz cost hn hl hr ht
    (fun q => (low q).grow (le_max_left K J)) (fun q => (high q).grow (le_max_right K J)))

end Voronoi.Rate
