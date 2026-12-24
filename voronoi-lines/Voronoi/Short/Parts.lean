import Voronoi.Short.Order

/-!
# Width groups, scalar bands and constant partitions
-/

namespace Voronoi.Short

open Finset Exponent Exponent.Count Nearest Budget Orders
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {α β γ ι κ : Type} {s t r d n m k b h q j a L : ℕ}
variable {f g l : ℕ → ℕ} {S : Sample R3 χ} {G : TestGraph S q} {N : R3}
variable {K H p ξ C c η δ M R : ℝ} {D : ℕ}
variable {P Q W : ℕ → Sample R3 χ → Prop} {u v : ℕ}

namespace Feasible

variable {U₀ : (ℕ → ℕ) → Prop}

def BandTest (Q : Sample R3 χ → Prop) (q b l : ℕ) (K : ℝ) (S : Sample R3 χ) :=
  ∃ f : Finset S.label → ℝ, (∀ i ∈ S.M, 0 < f i) ∧
    (∀ i ∈ S.M, ∀ j ∈ S.M, Dyadic.idx (f i) < Dyadic.idx (f j) → K*f i < f j) ∧
    (∀ B : Series S f b K, Sparse univ B.record q l) ∧
    ∀ U, ∀ h : U ⊆ S.M, OneBand U f → Represents Q (S.within U h)

theorem group (next : Feasible a Q U₀)
    (plan : ∀ q S, P q S → ∃ (x : Finset S.label → R3) (a : Finset S.label → ℝ),
      (∀ i ∈ S.M, 0 < a i) ∧
      ∀ (c : Finset S.label → ℕ × ℕ) i, i ∈ S.M →
      ∀ g, Grouping.Class (S.piece c i).M x a g → Q q (S.piece c i)) : Feasible (a+1) P U₀ := by
  obtain ⟨D,pack⟩ := Spatial.packing R3 4000
  refine next.split 1 (D*2+1) ?_
  intro q S s
  obtain ⟨x,a,pos,good⟩ := plan q S s
  obtain ⟨g,c,G,bound⟩ := Grouping.grouping S.M x pos pack
  refine ⟨ℕ × ℕ,c,?_,fun i hi => represents (good c i hi g (G.restrict i))⟩
  rw [pow_one]
  convert bound.trans (Budget.groups_cost S.size _) using 1
  congr 2
  exact Subsingleton.elim _ _

theorem bands [Costs U₀] (next : Feasible a Q U₀) (K : ℝ) (b : ℕ) (pl : U₀ l)
    (plan : ∀ q S, P q S → ∃ f : Finset S.label → ℝ, (∀ i ∈ S.M, 0 < f i) ∧
      (∀ B : Series S f b K, Sparse univ B.record q (l (levels S.n))) ∧
      ∀ U, ∀ h : U ⊆ S.M, OneBand U f → Represents (Q q) (S.within U h)) :
    Feasible a P U₀ := by
  obtain ⟨J,gap⟩ := pow_unbounded_of_one_lt K (by norm_num : (1:ℝ) < 2)
  have grouped : Feasible a (fun q S => BandTest (Q q) q b (l (levels S.n)) K S) U₀ := by
    refine next.ordered b pl ?_
    intro q S h
    obtain ⟨f,pos,apart,cover,leaf⟩ := h
    refine ⟨Dyadic.idx ∘ f,fun w => Series.extract w apart cover,?_⟩
    intro i _
    apply leaf (fiber S.M (Dyadic.idx ∘ f) i) (fun _ z => (mem_fiber.mp z).1)
    refine ⟨2^Dyadic.idx (f i),by positivity,?_⟩
    intro j hj
    obtain ⟨m,e⟩ := mem_fiber.mp hj
    exact Dyadic.band (pos _ m) e
  refine grouped.fixed_partition (J+1) ?_
  intro q S s
  obtain ⟨f,pos,cover,leaf⟩ := plan q S s
  let c := Dyadic.color (J) ∘ f
  refine ⟨Fin (J+1),c,(card_le_univ _).trans_eq (Fintype.card_fin _),?_⟩
  intro i _
  apply represents
  let U := fiber S.M c i
  have sub : U ⊆ S.M := fun _ z => (mem_fiber.mp z).1
  refine ⟨f,fun _ hj => pos _ (sub hj),?_,?_,?_⟩
  · intro j hj k hk lt
    exact Dyadic.gap gap.le (pos _ (sub hj)) (pos _ (sub hk))
      ((mem_fiber.mp hj).2.trans (mem_fiber.mp hk).2.symm) lt
  · intro A
    exact (cover (Series.extend (S:=S) (sub:=sub) A)).mono fun _ _ g =>
      Series.extend_record (S:=S) (sub:=sub) (A:=A) g
  · intro V h w
    exact leaf V (h.trans sub) w

theorem mesh (next : Feasible a Q U₀) (K : ℝ) (p : 0 < δ)
    (plan : ∀ q S, P q S → ∃ f : Finset S.label → R3,
      (∀ i ∈ S.M, ‖f i‖ ≤ K) ∧
      ∀ U, ∀ h : U ⊆ S.M, (∀ i ∈ U, ∀ j ∈ U, ‖f i-f j‖ < δ) →
        Represents (Q q) (S.within U h)) : Feasible a P U₀ := by
  obtain ⟨m,c,t⟩ := Exponent.mesh R3 K p
  refine next.fixed_partition m ?_
  intro q S s
  obtain ⟨f,bd,step⟩ := plan q S s
  refine ⟨Fin m,c ∘ f,(card_le_univ _).trans_eq (Fintype.card_fin _),?_⟩
  intro i _
  have sub : (S.piece (c ∘ f) i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  apply step _ sub
  intro j hj k hk
  exact t _ _ (bd j (sub hj)) (bd k (sub hk))
    ((mem_fiber.mp hj).2.trans (mem_fiber.mp hk).2.symm)

theorem classes (S : Sample R3 χ) (η : ℝ) :
    ∃ (β : Type) (z : Finset S.label → β), (S.M.image z).card ≤ 16 ∧
      ∀ i ∈ S.M, Classified η (S.piece z i) := by
  let f := fun (i : Finset S.label) (r : Fin (S.k+2)) =>
    decide (∃ x ∈ i, S.color x = r ∧ ‖S.Q i x‖ ≤ η*S.d i)
  refine ⟨_,f,(card_le_univ _).trans ?_,?_⟩
  · rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.add_le_add_right S.small 2)).trans
      (by decide)
  intro i _
  have mem : (S.piece f i).M ⊆ S.M := fun _ z => (mem_fiber.mp z).1
  intro x
  have eq (j) (hj : j ∈ (S.piece f i).M) : f j (S.color x) = f i (S.color x) :=
    congrFun (mem_fiber.mp hj).2 _
  by_cases z : f i (S.color x) = true
  · left
    intro j hj hx
    obtain ⟨y,hy,e,w⟩ := of_decide_eq_true ((eq j hj).trans z)
    have same : y = x := S.s.inj j (mem hj) hy hx e
    subst y
    exact w
  · right
    intro j hj hx
    exact (lt_of_not_ge (fun e => z ((eq j hj).symm.trans (decide_eq_true ⟨x,hx,rfl,e⟩)))).le

theorem classify (η : ℝ) (next : Feasible a (fun q S => P q S ∧ Classified η S) U₀)
    (sub : ∀ q S, P q S → ∀ U, ∀ h : U ⊆ S.M, P q (S.within U h)) : Feasible a P U₀ := by
  refine next.fixed_partition 16 ?_
  intro q S s
  obtain ⟨β,z,sz,g⟩ := classes S η
  exact ⟨β,z,sz,fun i hi =>
    represents ⟨sub q _ s _ (fun _ h => (mem_fiber.mp h).1),g i hi⟩⟩

end Feasible

end
end Voronoi.Short
