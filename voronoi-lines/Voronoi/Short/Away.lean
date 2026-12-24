import Voronoi.Short.Flags
import Voronoi.Short.Repeated
import Voronoi.Log.MixedBand

/-!
# A single diameter order away from the axis
-/

namespace Voronoi.Short

open Finset Exponent Exponent.Count Nearest Budget Orders
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {α β γ ι κ : Type} {s t r d n m k b h q j a L : ℕ}
variable {f g l : ℕ → ℕ} {S : Sample R3 χ} {G : TestGraph S q} {N : R3}
variable {K H p ξ C c η δ M R : ℝ} {D : ℕ}

variable {k : ℝ}

theorem away_prepare {Λ : (ℕ → ℕ) → Prop} [Costs Λ] (pC : 0 < C) (pc : 0 < c) (pk : 0 < k)
    (next : Repeated (χ:=χ) (OffAxis.Prepared C H c k) Λ) : Repeated (χ:=χ) (OffAxis C H c) Λ := by
  obtain ⟨m,code,step⟩ := Exponent.mesh R3 1 (by positivity : 0 < k/(8*C))
  refine next.partition (m*2) ?_
  rintro S ⟨sm,N,z,a⟩
  let P (i) := ∃ x ∈ i, S.d i/2 ≤ ‖S.Q i x‖ ∧ inner ℝ (S.T N i) (S.Q i x) ≤ k*S.d i
  let f := fun i => (code (S.T N i),decide (P i))
  refine ⟨_,f,(card_le_univ _).trans (by simp),?_⟩
  intro i _
  have sub : (S.piece f i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have eq (j) (hj : j ∈ (S.piece f i).M) : f j = f i := (mem_fiber.mp hj).2
  refine ⟨sm.sub sub,N,decide (P i),z.sub sub,a.sub sub,?_,?_⟩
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

theorem away_order_cost {Λ : (ℕ → ℕ) → Prop} [Costs Λ] (V : Motion χ) (P : Angles χ)
    (pv : Λ (V.price V.need)) (pz : Λ P.labels) (big : 201 ≤ C) (large : 2*C ≤ H)
    (hcap0 : 2*C ≤ (P.atQ 0).δ*H)
    (pc : 0 < c) (pk : 0 < k) (sk : k ≤ 1) (rate : 100*C*k = 1)
    (tiny0 : η ≤ (P.atQ 0).δ*c) (size : η ≤ 1) (M : Log.Arc.Family R3 C c η χ) :
    Repeated (χ:=χ) (OffAxis.Prepared C H c k) Λ := by
  have pC : 0 < C := by linarith only [big]
  have r : 1 < 1+k/(C+1) := lt_add_of_pos_right _ (by positivity)
  obtain ⟨w,pw,grow⟩ := Flags.length_exists (P.atQ 0) r
  let n := V.need
  let m := P.b*w
  let gap := max (max (4*C^2/(k*c)) (201/(k/16))) (max M.K (100*201/M.δ))
  have cost := Costs.add (Costs.add (Costs.mul (Costs.constant (m^n)) pv) (Costs.mul (Costs.constant n) pz))
    (Costs.add pv (Costs.constant M.l))
  refine Repeated.classify η ?_ (fun _ s _ sub => s.sub sub)
  refine Repeated.classify M.δ ?_ (fun _ s _ sub => ⟨s.1.sub sub,s.2.sub sub⟩)
  refine ⟨gap,2*Flags.count n m + n + M.b,_,cost,?_⟩
  rintro q S ⟨⟨⟨sm,N,dir,A,a,t⟩,one⟩,two⟩
  let mix := M.atQ q
  let p := P.atQ q
  have hcap : 2*C ≤ p.δ*H := hcap0
  have tiny : η ≤ p.δ*c := tiny0
  let K := max (max (4*C^2/(k*c)) (201/(k/16))) (max mix.K (100*201/mix.δ))
  have step : 4*C^2 ≤ k*c*K := (div_le_iff₀' (by positivity : 0 < k*c)).mp
    ((le_max_left _ _).trans (le_max_left _ _))
  have adv : 201 ≤ k/16*K := (div_le_iff₀' (by positivity : 0 < k/16)).mp
    ((le_max_right _ _).trans (le_max_left _ _))
  have gap : mix.K ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have gr : 100*201 ≤ mix.δ*K := (div_le_iff₀' mix.pos).mp
    ((le_max_right _ _).trans (le_max_right _ _))
  let b := 2*Flags.count n m + n + mix.b
  intro B
  have t₁ : 2*Flags.count n m ≤ b := by unfold b; omega
  have t₂ : n ≤ b := by unfold b; omega
  have t₃ : mix.b ≤ b := by unfold b; omega
  have small := flags V P (B.take t₁ le_rfl)
    (OffAxis.data p A big sm large hcap a pc t pk sk rate step adv tiny) (by linarith only [sk]) le_rfl pw le_rfl
      grow
  have both : Sparse univ (fun x y => (Huge S mix.δ x ∧ Huge S mix.δ y) ∧
      (B.take t₂ le_rfl).record x y) q (V.price n (levels S.n)) := by
    refine (B.take t₂ le_rfl).progress_with (V.test q) le_rfl mix.pos (by norm_num : (0:ℝ) < 201)
      (by linarith only [mix.small,size]) gr ?_
    intro x y g v
    obtain ⟨i,hi,z⟩ := g.2 v
    refine ⟨i,hi,z,?_⟩
    intro u hu
    have d : Huge S mix.δ u :=
      hu.elim (fun e => e.symm ▸ g.1.1) (fun e => e.symm ▸ g.1.2)
    exact ⟨d i z.mem (z.mem_of hu),sm.1 i z.mem u (z.mem_of hu)⟩
  have mixed := M.cover q S N A a (B.take t₃ gap)
  refine (small.union (both.union mixed)).reorder ?_
  intro x y g
  rcases one.split two mix.small x y with h|h|h|h
  · exact .inl (.inl ⟨h,g.take t₁ le_rfl⟩)
  · exact .inl (.inr (.inl ⟨h,g.take t₂ le_rfl⟩))
  · exact .inl (.inr (.inr ⟨h,g.take t₃ gap⟩))
  · exact .inr (.inr (.inr ⟨h,g.flip.take t₃ gap⟩))

theorem away_order (V : Motion χ) (P : Angles χ) (big : 201 ≤ C) (large : 2*C ≤ H)
    (hcap0 : 2*C ≤ (P.atQ 0).δ*H)
    (pc : 0 < c) (pk : 0 < k) (sk : k ≤ 1) (rate : 100*C*k = 1)
    (tiny0 : η ≤ (P.atQ 0).δ*c) (size : η ≤ 1) (M : Log.Arc.Family R3 C c η χ) :
    Repeated (χ:=χ) (OffAxis.Prepared C H c k) := 
  away_order_cost V P (V.slow _) P.slow big large hcap0 pc pk sk rate tiny0 size M

theorem away_test_cost {Λ : (ℕ → ℕ) → Prop} [Costs Λ] [Geometry χ] (V : Motion χ) (P : Angles χ)
    (pv : Λ (V.price V.need)) (pz : Λ P.labels) (big : 201 ≤ C) (large : 2*C ≤ H)
    (hcap : 2*C ≤ (P.atQ 0).δ*H)
    (pc : 0 < c) (low : c ≤ 1/100) : Repeated (χ:=χ) (OffAxis C H c) Λ := by
  let p := P.atQ 0
  let k := 1/(100*C)
  let η := min (p.δ*c) (1/4)
  have pC : 0 < C := by linarith only [big]
  have pk : 0 < k := by unfold k; positivity
  have sk : k ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith only [big])
  have rate : 100*C*k = 1 := mul_div_cancel₀ _ (by positivity)
  have hp := p.pos
  have pos : 0 < η := by unfold η; positivity
  have size : η ≤ 1/4 := min_le_right _ _
  obtain ⟨t⟩ := Geometry.mixed (χ:=χ) big pc low pos size
  exact away_prepare pC pc pk (away_order_cost V P pv pz big large hcap pc pk sk rate
    (min_le_left _ _) (by linarith only [size]) t)

theorem away_test [Geometry χ] (V : Motion χ) (P : Angles χ) (big : 201 ≤ C) (large : 2*C ≤ H)
    (hcap : 2*C ≤ (P.atQ 0).δ*H)
    (pc : 0 < c) (low : c ≤ 1/100) : Repeated (χ:=χ) (OffAxis C H c) := 
  away_test_cost V P (V.slow _) P.slow big large hcap pc low

theorem away_axis [Geometry χ] (V : Motion χ) (P : Angles χ) (big : 201 ≤ C) (large : 2*C ≤ H)
    (hcap : 2*C ≤ (P.atQ 0).δ*H)
    (pc : 0 < c) (low : c ≤ 1/100) (diam : Feasible (χ:=χ) 0 (fun _ => DiameterBand C H)) :
    Feasible (χ:=χ) 0 (fun _ => OffAxis C H c) := by
  refine (away_test V P big large hcap pc low).count (diam.mono ?_) ?_
  · rintro _ _ ⟨⟨sm,N,a,_⟩,h⟩
    exact ⟨⟨sm,N,a⟩,h⟩
  · rintro _ ⟨sm,N,a,z⟩ _ h
    exact ⟨sm.sub h,N,a.sub h,z.sub h⟩

end
end Voronoi.Short
