import Voronoi.Breadth.Outer
import Voronoi.Guard.All

/-!
# Normal caps and dyadic radius classes
-/

namespace Voronoi.Breadth

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {tag : Keys S n} {val : Value S} {z z' : S.label}
open Bundle
variable {m l₀' : ℕ}

def Narrow (τ c : ℝ) (S : Sample R3 χ) := Spread S τ ∧ Aligned S c ∧
  ∀ i ∈ S.M, 4*S.d i ≤ c*S.r i

private theorem close (a : 4*S.d i ≤ c*S.r i) (m : i ∈ S.M) (b : x ∈ i) (d : y ∈ i) :
    ‖normal S i x-normal S i y‖ ≤ c/4 := by
  apply le_of_mul_le_mul_left _ (S.positive_r _ m)
  rw [same_station m,← dist_eq_norm]
  have z : dist (S.Q i y) (S.Q i x) ≤ S.d i := (S.s.mark _ m).spread _ d _ b
  linarith only [a,z]

/-- The same cap partition works for every measuring map. -/
theorem normal_cost (p : Setup c ε η J) :
    ∃ K : ℕ, ∀ {Q U : Sample R3 χ → Prop} {f : ℕ → ℕ} (_ : Guard.Pays U f)
    (_ : ∀ (S : Sample R3 χ), Q S → ∀ i ∈ S.M, 4*S.d i ≤ c*S.r i)
    (_ : ∀ (S : Sample R3 χ), Q S → ∀ I (a : I ⊆ S.M), Common (S.within I a) c →
      BandGap J (S.within I a) → U (S.within I a)), Guard.Pays Q (fun l => K * f l) := by
  obtain ⟨d,r,v⟩ := mesh R3 1 (half_pos p.pos)
  obtain ⟨b,h⟩ := pow_unbounded_of_one_lt J (by norm_num : (1:ℝ) < 2)
  let α := Fin d × Fin (b+1)
  refine ⟨Fintype.card α,?_⟩
  intro Q U f cost slim plan
  refine cost.layers (fun _ => Fintype.card α) ?_
  intro S h₀
  have t := slim S h₀
  obtain ⟨z,e⟩ := S.choose_role 0
  let k := fun i => (r (normal S i (z i)),Dyadic.color b (S.r i))
  refine ⟨α,k,card_le_univ _,?_⟩
  intro i _
  have sub : (S.piece k i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have eq {j l} (m : j ∈ (S.piece k i).M) (n : l ∈ (S.piece k i).M) :
      k j = k l := (mem_fiber.mp m).2.trans (mem_fiber.mp n).2.symm
  refine plan S h₀ _ sub ?_ ?_
  · intro j m x w l n y o
    have X := (e _ (sub m)).1
    have Y := (e _ (sub n)).1
    change ‖normal S j x-normal S l y‖ ≤ c
    have b := v _ _ (norm_normal (sub m) X).le (norm_normal (sub n) Y).le
      (congrArg Prod.fst (eq m n))
    linarith only [b,close (t _ (sub m)) (sub m) w X,close (t _ (sub n)) (sub n) Y o,
      norm_sub_le_norm_sub_add_norm_sub (normal S j x) (normal S j (z j)) (normal S l y),
      norm_sub_le_norm_sub_add_norm_sub (normal S j (z j)) (normal S l (z l)) (normal S l y)]
  · intro j m l n d
    exact (Dyadic.gap h.le (S.positive_r _ (sub m)) (S.positive_r _ (sub n))
      (congrArg Prod.snd (eq m n)) d).le

theorem by_normals {Λ : (ℕ → ℕ) → Prop} [Short.Costs Λ] {Q U : Sample R3 χ → Prop} (p : Setup c ε η J)
    (cost : Guard.Bound (χ:=χ) U Λ)
    (slim : ∀ (S : Sample R3 χ), Q S → ∀ i ∈ S.M, 4*S.d i ≤ c*S.r i)
    (plan : ∀ (S : Sample R3 χ), Q S → ∀ I (a : I ⊆ S.M), Common (S.within I a) c →
      BandGap J (S.within I a) → U (S.within I a)) : Guard.Bound (χ:=χ) Q Λ := by
  obtain ⟨K,r⟩ := normal_cost (χ:=χ) p
  obtain ⟨f,s,h⟩ := cost
  exact ⟨_,Short.Costs.mul (Short.Costs.constant K) s,r (f:=f) h slim plan⟩

theorem narrow {j₀ : ℕ} (V : Motion χ) (P : Angles χ)
    (pv : Agreement.Bound j₀ (V.price V.need)) (pz : Agreement.Bound j₀ P.labels) (a : 0 < τ) (p : Setup c ε η J)
    (g : 100*c ≤ (P.atQ 0).δ) (l : 1000*c ≤ τ^2) (u : 200*c ≤ τ) :
    Guard.Bound (χ:=χ) (Narrow τ c) (Agreement.Bound j₀) := by
  refine by_normals p (started V P pv pz p g) (fun _ x => x.2.2) ?_
  rintro S ⟨q,f,t⟩ I sub cap bands
  have align : Aligned (S.within I sub) c :=
    fun _ m _ b _ n _ d => f _ (sub m) _ b _ (sub n) _ d
  refine ⟨align,cap,bands,?_,far (fun _ m => q _ (sub m)) align a p.pos l u⟩
  intro j m
  change S.d j ≤ c*S.r j
  linarith only [t j (sub m),S.positive_d _ (sub m)]

theorem spread_orient (g : Spread S τ) (N : R3) : Spread (orient S N) τ := by
  intro i m
  obtain ⟨x,h,y,l,b⟩ := g _ m
  refine ⟨x,h,y,l,?_⟩
  change τ*S.d i ≤ ‖((S.L x).face N).residual (((S.L y).face N).foot (S.X i))‖
  rw [((S.L y).face_same N).foot,Site.residual,((S.L x).face_same N).foot]
  exact b

def Cap (τ c : ℝ) (S : Sample R3 χ) := Spread S τ ∧
  ∀ i ∈ S.M, ∀ x ∈ i, ∀ y ∈ i, gap (S.L x).u (S.L y).u ≤ c/4

theorem cap {j₀ : ℕ} (V : Motion χ) (P : Angles χ)
    (pv : Agreement.Bound j₀ (V.price V.need)) (pz : Agreement.Bound j₀ P.labels) (a : 0 < τ) (p : Setup c ε η J)
    (g : 100*c ≤ (P.atQ 0).δ) (l : 1000*c ≤ τ^2) (u : 200*c ≤ τ) :
    Guard.Bound (χ:=χ) (Cap τ c) (Agreement.Bound j₀) := by
  have aligned : Guard.Bound (χ:=χ) (fun S => Spread S τ ∧ Aligned S c) (Agreement.Bound j₀) := by
    refine (Guard.Bound.from_feasible (Guard.wide_count_cost V P pv pz (4/c))).split
      (narrow V P pv pz a p g l u) ?_
    rintro S ⟨q,b⟩
    let f := fun i => decide (S.r i ≤ 4/c*S.d i)
    refine ⟨f,?_⟩
    intro i _
    have sub : (S.piece f i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
    by_cases w : f i = true
    · exact .inl (fun _ m => of_decide_eq_true ((mem_fiber.mp m).2.trans w))
    refine .inr ⟨fun _ m => q _ (sub m),fun _ m _ h _ n _ y => b _ (sub m) _ h _ (sub n) _ y,?_⟩
    intro j m
    have d : 4/c*S.d j < S.r j := lt_of_not_ge
      (fun r => w ((mem_fiber.mp m).2.symm.trans (decide_eq_true r)))
    rw [div_mul_eq_mul_div] at d
    exact ((div_lt_iff₀ p.pos).mp d).le.trans_eq (mul_comm _ _)
  have facing : Guard.Bound (χ:=χ) (fun S => ∃ N, Spread (orient S N) τ ∧ Aligned (orient S N) c) (Agreement.Bound j₀) := by
    obtain ⟨f,s,h⟩ := aligned
    exact ⟨f,s,fun S ⟨N,l⟩ => h (orient S N) l⟩
  obtain ⟨m,r,small⟩ := mesh R3 1 (div_pos p.pos (by norm_num : (0:ℝ) < 4))
  refine facing.partition m ?_
  rintro S ⟨q,b⟩
  obtain ⟨x,d⟩ := S.choose_role 0
  let f := fun i => r (S.L (x i)).u
  refine ⟨Fin m,f,(card_le_univ _).trans (by simp),?_⟩
  intro i _
  let N := (S.L (x i)).u
  have sub : (S.piece f i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have near (j) (w : j ∈ (S.piece f i).M) (y) (e : y ∈ j) :
      ‖((S.L y).face N).u-N‖ ≤ c/2 := by
    have v := small _ _ (S.L (x j)).unit.le (S.L (x i)).unit.le (mem_fiber.mp w).2
    rw [← dist_eq_norm] at v
    rw [face_gap _ (S.L (x i)).unit]
    exact (gap_triangle _ (S.L (x j)).u _).trans (by
      linarith only [v,b _ (sub w) _ e _ (d _ (sub w)).1])
  refine ⟨N,spread_orient (S:=S.piece f i) (fun _ m => q _ (sub m)) N,?_⟩
  intro j m y h k v z t
  change ‖((S.L y).face N).u-((S.L z).face N).u‖ ≤ c
  have r := norm_sub_le_norm_sub_add_norm_sub ((S.L y).face N).u N ((S.L z).face N).u
  rw [norm_sub_rev N] at r
  linarith only [r,near j m y h,near k v z t]

end
end Voronoi.Breadth

