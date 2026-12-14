import Voronoi.Rate.AxisCosts

/-!
# Diameter order away from the axis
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

open Exponent.Budget

variable {k : ℝ}

theorem away_prepare (pC : 0 < C) (pc : 0 < c) (pk : 0 < k)
    (next : Fits (fun _ => OffAxis.Prepared C H c k)) : Fits (fun _ => OffAxis C H c) := by
  obtain ⟨m,code,step⟩ := Exponent.mesh R3 1 (by positivity : 0 < k/(8*C))
  refine next.fixed_partition (Expo.const (m*2)) ?_
  rintro _ S ⟨sm,N,z,a⟩
  let P (i) := ∃ x ∈ i, S.d i/2 ≤ ‖S.Q i x‖ ∧ inner ℝ (S.T N i) (S.Q i x) ≤ k*S.d i
  let f := fun i => (code (S.T N i),decide (P i))
  refine ⟨_,f,(card_le_univ _).trans (by simp),?_⟩
  intro i _
  have sub : (S.piece f i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have eq (j) (hj : j ∈ (S.piece f i).M) : f j = f i := (mem_fiber.mp hj).2
  refine represents ⟨sm.sub sub,N,decide (P i),z.sub sub,a.sub sub,?_,?_⟩
  · intro l hl j hj
    exact (step _ _ (a.unit pc (sub hj)).le (a.unit pc (sub hl)).le
      (congrArg Prod.fst ((eq _ hj).trans (eq _ hl).symm))).le
  · intro j hj
    have e : decide (P j) = decide (P i) := congrArg Prod.snd (eq _ hj)
    rw [← e]
    by_cases h : P j
    · obtain ⟨x,hx,r,v⟩ := h
      exact ⟨x,hx,r,(decide_eq_true v).trans (decide_eq_true ⟨x,hx,r,v⟩).symm⟩
    · obtain ⟨x,hx,r⟩ := Sample.far (sub hj)
      exact ⟨x,hx,r,(decide_eq_false (fun w => h ⟨x,hx,r,w⟩)).trans (decide_eq_false h).symm⟩

theorem away_order (P : PolarCosts) (big : 201 ≤ C) (large : 2*C ≤ H)
    (hcap0 : 2*C ≤ (P.test 0).δ*H)
    (pc : 0 < c) (pk : 0 < k) (sk : k ≤ 1) (rate : 100*C*k = 1)
    (tiny0 : η ≤ (P.test 0).δ*c) (size : η ≤ 1) (M : MixedCosts C c η)
    (diam : Fits (fun _ => DiameterBand C H)) :
    Fits (fun _ => OffAxis.Prepared C H c k) := by
  obtain ⟨D,pd,comp⟩ := lifted
  have pC : 0 < C := by linarith only [big]
  have r : 1 < 1+k/(C+1) := lt_add_of_pos_right _ (by positivity)
  obtain ⟨w,pw,grow⟩ := Flags.length_exists (P.test 0) r
  have n' := pd.lifted
  have m' := P.steps.mul (Poly.const w)
  have length := ((n'.flagCount m').add n').add M.steps
  have cost := (n'.flagCost m' P.codes).add (n'.liftedCost.add M.codes)
  have md : Magn (fun q => 201/(M.test q).δ) := by
    simp_rw [M.fixed]
    exact Magn.const _
  have mg := (Magn.const (max (4*C^2/(k*c)) (201/(k/16)))).max (M.gap.max md)
  refine Fits.classify (fun _ => η) ?_ (fun _ _ s _ sub => s.sub sub)
  refine Fits.classify (fun q => (M.test q).δ) ?_ (fun _ _ s _ sub => ⟨s.1.sub sub,s.2.sub sub⟩)
  refine diam.bands mg length cost ?_
  rintro q S ⟨⟨⟨sm,N,dir,A,a,t⟩,one⟩,two⟩
  let mix := M.test q
  let p := P.test q
  have hcap : 2*C ≤ p.δ*H := by rw [show p.δ = _ from P.fixed q]; exact hcap0
  have tiny : η ≤ p.δ*c := by rw [show p.δ = _ from P.fixed q]; exact tiny0
  let K := max (max (4*C^2/(k*c)) (201/(k/16))) (max mix.K (201/mix.δ))
  have step : 4*C^2 ≤ k*c*K := (div_le_iff₀' (by positivity : 0 < k*c)).mp
    ((le_max_left _ _).trans (le_max_left _ _))
  have adv : 201 ≤ k/16*K := (div_le_iff₀' (by positivity : 0 < k/16)).mp
    ((le_max_right _ _).trans (le_max_left _ _))
  have gap : mix.K ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have gr : 201 ≤ mix.δ*K := (div_le_iff₀' mix.pos).mp
    ((le_max_right _ _).trans (le_max_right _ _))
  let n := LiftedSlice.length q (D q)
  let m := p.b*w
  let b := Flags.count n m + n + mix.b
  refine ⟨S.d,S.positive_d,?_,fun _ sub band =>
    represents ⟨⟨sm.sub sub,N,A.sub sub⟩,band⟩⟩
  intro B
  have t₁ : Flags.count n m ≤ b := by unfold b; omega
  have t₂ : n ≤ b := by unfold b; omega
  have t₃ : mix.b ≤ b := by unfold b; omega
  have small := Flags.cover (B.take t₁ le_rfl)
    (OffAxis.data p A big sm large hcap a pc t pk sk rate step adv tiny) Forward.f (comp q) le_rfl pw le_rfl
      (by rw [P.gap]; exact grow)
  have both : Sparse univ (fun x y => (Huge S mix.δ x ∧ Huge S mix.δ y) ∧
      (B.take t₂ le_rfl).record x y) q (LiftedSlice.cost n * levels S.n) := by
    refine Sparse.grow ?_ (Nat.le_mul_of_pos_right _ (levels_pos S.n))
    refine (B.take t₂ le_rfl).progress Forward.f (comp q) le_rfl mix.pos (by norm_num : (0:ℝ) < 201)
      (by linarith only [mix.small,size]) gr ?_
    intro x y g v
    obtain ⟨i,hi,z⟩ := g.2 v
    refine ⟨i,hi,z,?_⟩
    intro u hu
    have d : Huge S mix.δ u :=
      hu.elim (fun e => e.symm ▸ g.1.1) (fun e => e.symm ▸ g.1.2)
    exact ⟨d i z.mem (z.mem_of hu),sm.1 i z.mem u (z.mem_of hu)⟩
  have mixed := mix.cover S N A a sm.1 (B.take t₃ gap)
  rw [Nat.add_mul,Nat.add_mul]
  refine (small.union (both.union mixed)).reorder ?_
  intro x y g
  rcases one.split two mix.small x y with h|h|h|h
  · exact .inl (.inl ⟨h,g.take t₁ le_rfl⟩)
  · exact .inl (.inr (.inl ⟨h,g.take t₂ le_rfl⟩))
  · exact .inl (.inr (.inr ⟨h,g.take t₃ gap⟩))
  · exact .inr (.inr (.inr ⟨h,g.flip.take t₃ gap⟩))

theorem away_axis (P : PolarCosts) (big : 201 ≤ C) (large : 2*C ≤ H)
    (hcap : 2*C ≤ (P.test 0).δ*H)
    (pc : 0 < c) (low : c ≤ 1/100) (diam : Fits (fun _ => DiameterBand C H)) :
    Fits (fun _ => OffAxis C H c) := by
  let p := P.test 0
  let k := 1/(100*C)
  let η := min (p.δ*c) (1/4)
  have pC : 0 < C := by linarith only [big]
  have pk : 0 < k := by unfold k; positivity
  have sk : k ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith only [big])
  have rate : 100*C*k = 1 := mul_div_cancel₀ _ (by positivity)
  have hp := p.pos
  have pos : 0 < η := by unfold η; positivity
  have size : η ≤ 1/4 := min_le_right _ _
  obtain ⟨t⟩ := mixed_stage big pc low pos size
  exact away_prepare pC pc pk (away_order P big large hcap pc pk sk rate
    (min_le_left _ _) (by linarith only [size]) t diam)

end Voronoi.Rate
