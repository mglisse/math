import Voronoi.Exponent.SizeTags

/-!
# Diameter order for the marks away from the axis

Use exactly the same order and the same terminal for all projections.
Only the sparse covers of the records are different.
-/

namespace Voronoi.Exponent.Nearest

open Finset Count Budget Polar
open scoped Classical

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {q D : ℕ} {S : Sample E χ} {C H η k K c : ℝ} {N : E}
variable {dir : Bool}

structure MixedTest (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q : ℕ) (C c η : ℝ) (χ : Option ℕ := none) where
  δ : ℝ
  pos : 0 < δ
  small : δ ≤ η
  K : ℝ
  b : ℕ
  l : ℕ
  cover : ∀ (S : Sample E χ) (N : E), Axis S N C → Away S N c → Positioned S →
    ∀ B : Series S S.d b K,
      Sparse univ (fun x y => (Tiny S δ x ∧ Huge S η y) ∧ B.record x y) q (l*levels S.n)

def OffAxis (C H c : ℝ) (S : Sample E χ) :=
  SmallDiameter H S ∧ ∃ N, Axis S N C ∧ Away S N c

namespace OffAxis

def Prepared (C H c k : ℝ) (S : Sample E χ) :=
  SmallDiameter H S ∧ ∃ N dir, Axis S N C ∧ Away S N c ∧ Criterion S N k C dir

theorem Prepared.sub {U : Finset (Finset S.label)} (a : Prepared C H c k S) (h : U ⊆ S.M) :
    Prepared C H c k (S.within U h) := by
  obtain ⟨sm,N,dir,z,r,t⟩ := a
  exact ⟨sm.sub h,N,dir,z.sub h,r.sub h,t.sub h⟩

theorem prepare [ProperSpace E] (pC : 0 < C) (pc : 0 < c) (pk : 0 < k)
    (next : Solved (Prepared C H c k) q (E:=E)) : Solved (OffAxis C H c) q (E:=E) := by
  obtain ⟨m,code,step⟩ := Exponent.mesh E 1 (by positivity : 0 < k/(8*C))
  refine next.fixed_partition (m*2) ?_
  rintro S ⟨sm,N,z,a⟩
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

theorem data (p : Test E q χ) (A : Axis S N C) (big : 201 ≤ C)
    (sm : SmallDiameter H S) (large : 2*C ≤ H) (hcap : 2*C ≤ p.δ*H)
    (a : Away S N c) (pc : 0 < c) (t : Criterion S N k C dir)
    (pk : 0 < k) (sk : k ≤ 1) (rate : 100*C*k = 1) (step : 4*C^2 ≤ k*c*K)
    (adv : 201 ≤ k/16*K) (tiny : η ≤ p.δ*c) :
    Flags.Data S S.d p K (1+k/(C+1)) (k/16) N dir
      (fun x y => Tiny S η x ∧ Tiny S η y) := by
  have pC : 0 < C := by linarith only [big]
  refine ⟨A.unit,sm.1,by positivity,by exact lt_add_of_pos_right _ (by positivity),?_,?_,?_⟩
  · intro i hi j _ g
    linarith only [mul_le_mul_of_nonneg_right adv (S.positive_d i hi).le,
      mul_lt_mul_of_pos_left g (by positivity : 0 < k/16)]
  · intro i hi j hj g x y _ b low
    have o (u : S.label) := a.order (y:=u) pc A sm.1 big pk sk rate t step hi hj g
    exact low.elim (fun h => o x b.left h.le) (fun h => o y b.right h.le)
  · intro i _ j hj _ x y pair _ b _
    refine ⟨b,A.alt hj,a.view pc A hj,A.cap sm large p.pos hcap hj,?_⟩
    intro z hz
    have l : Tiny S η z := hz.elim (fun e => e.symm ▸ pair.1) (fun e => e.symm ▸ pair.2)
    apply (l _ hj (b.mem_of hz)).trans
    change η*S.d j ≤ p.δ*‖S.W N j‖
    linarith only [mul_le_mul_of_nonneg_right tiny (S.positive_d j hj).le,
      mul_le_mul_of_nonneg_left (a j hj) p.pos.le]

theorem ordered (seed : Frame E) (comp : LiftedSlice.Uniform E q D)
    (p : Test E q) (big : 201 ≤ C) (large : 2*C ≤ H) (hcap : 2*C ≤ p.δ*H)
    (pc : 0 < c) (pk : 0 < k) (sk : k ≤ 1) (rate : 100*C*k = 1)
    (tiny : η ≤ p.δ*c) (size : η ≤ 1) (mix : MixedTest E q C c η)
    (diam : Solved (DiameterBand C H) q (E:=E)) :
    Solved (Prepared C H c k) q (E:=E) := by
  let K := max (max (4*C^2/(k*c)) (201/(k/16))) (max mix.K (201/mix.δ))
  have pC : 0 < C := by linarith only [big]
  have step : 4*C^2 ≤ k*c*K := (div_le_iff₀' (by positivity : 0 < k*c)).mp
    ((le_max_left _ _).trans (le_max_left _ _))
  have adv : 201 ≤ k/16*K := (div_le_iff₀' (by positivity : 0 < k/16)).mp
    ((le_max_right _ _).trans (le_max_left _ _))
  have gap : mix.K ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have gr : 201 ≤ mix.δ*K := (div_le_iff₀' mix.pos).mp
    ((le_max_right _ _).trans (le_max_right _ _))
  have r : 1 < 1+k/(C+1) := lt_add_of_pos_right _ (by positivity)
  obtain ⟨w,pw,grow⟩ := Flags.length_exists p r
  let n := LiftedSlice.length q D
  let m := p.b*w
  let b := Flags.count n m + n + mix.b
  let l := Flags.cost n m p.l + (LiftedSlice.cost n + mix.l)
  refine Solved.classify η ?_ (fun _ s _ sub => s.sub sub)
  refine Solved.classify mix.δ ?_ (fun _ s _ sub => ⟨s.1.sub sub,s.2.sub sub⟩)
  refine diam.bands K b l ?_
  rintro S ⟨⟨⟨sm,N,dir,A,a,t⟩,one⟩,two⟩
  refine ⟨S.d,S.positive_d,?_,fun _ sub band =>
    represents ⟨⟨sm.sub sub,N,A.sub sub⟩,band⟩⟩
  intro B
  have t₁ : Flags.count n m ≤ b := by unfold b; omega
  have t₂ : n ≤ b := by unfold b; omega
  have t₃ : mix.b ≤ b := by unfold b; omega
  have small := Flags.cover (B.take t₁ le_rfl)
    (data p A big sm large hcap a pc t pk sk rate step adv tiny) seed comp le_rfl pw le_rfl grow
  have both : Sparse univ (fun x y => (Huge S mix.δ x ∧ Huge S mix.δ y) ∧
      (B.take t₂ le_rfl).record x y) q (LiftedSlice.cost n * levels S.n) := by
    refine Sparse.grow ?_ (Nat.le_mul_of_pos_right _ (levels_pos S.n))
    refine (B.take t₂ le_rfl).progress seed comp le_rfl mix.pos (by norm_num : (0:ℝ) < 201)
      (by linarith only [mix.small,size]) gr ?_
    intro x y g v
    obtain ⟨i,hi,z⟩ := g.2 v
    refine ⟨i,hi,z,?_⟩
    intro u hu
    have d : Huge S mix.δ u :=
      hu.elim (fun e => e.symm ▸ g.1.1) (fun e => e.symm ▸ g.1.2)
    exact ⟨d i z.mem (z.mem_of hu),sm.1 i z.mem u (z.mem_of hu)⟩
  have mixed := mix.cover S N A a sm.1 (B.take t₃ gap)
  unfold l
  rw [Nat.add_mul,Nat.add_mul]
  refine (small.union (both.union mixed)).reorder ?_
  intro x y g
  rcases one.split two mix.small x y with h|h|h|h
  · exact .inl (.inl ⟨h,g.take t₁ le_rfl⟩)
  · exact .inl (.inr (.inl ⟨h,g.take t₂ le_rfl⟩))
  · exact .inl (.inr (.inr ⟨h,g.take t₃ gap⟩))
  · exact .inr (.inr (.inr ⟨h,g.flip.take t₃ gap⟩))

theorem solve [ProperSpace E] (seed : Frame E) (comp : LiftedSlice.Uniform E q D)
    (p : Test E q) (big : 201 ≤ C) (large : 2*C ≤ H) (hcap : 2*C ≤ p.δ*H)
    (pc : 0 < c) (mix : ∀ η, 0 < η → η ≤ 1/4 → Nonempty (MixedTest E q C c η))
    (diam : Solved (DiameterBand C H) q (E:=E)) : Solved (OffAxis C H c) q (E:=E) := by
  let k := 1/(100*C)
  let η := min (p.δ*c) (1/4)
  have pC : 0 < C := by linarith only [big]
  have pk : 0 < k := by unfold k; positivity
  have sk : k ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith only [big])
  have rate : 100*C*k = 1 := mul_div_cancel₀ _ (by positivity)
  have hp := p.pos
  have pos : 0 < η := by unfold η; positivity
  have size : η ≤ 1/4 := min_le_right _ _
  obtain ⟨t⟩ := mix η pos size
  exact prepare pC pc pk (ordered seed comp p big large hcap pc pk sk rate
    (min_le_left _ _) (by linarith only [size]) t diam)

end OffAxis
end Voronoi.Exponent.Nearest
