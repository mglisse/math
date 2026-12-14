import Voronoi.Log.Programs

/-!
# Composing the ordered, spatial and grouping stages
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
open Nearest Budget Rate

variable {P Q W : ℕ → Sample R3 → Prop} {S : Sample R3}
variable {f g l : ℕ → ℕ} {u a L B : ℕ} {K δ : ℝ}

namespace Feasible

/-- A common payment for a tree and the programs at all its leaves. -/
def price (b B : ℕ) (f l : ℕ → ℕ) (h : ℕ) := h+h^b*(l h*h)+B+f h

theorem poly (pf : Poly f) (pl : Poly l) (b B : ℕ) : Poly (price b B f l) :=
  ((Poly.var.add ((Poly.var.pow b).mul (pl.mul Poly.var))).add (Poly.const B)).add pf

theorem step {a : ℕ} {p : Hierarchy (Finset S.label) β B a} {z : Finset S.label → β}
    (adapted : Adapted p S.M z (levels S.n))
    (r : Program univ (occurrences S.M) p.traces κ q (levels S.n)
      ((levels S.n)^b * (l (levels S.n)*levels S.n)) B 1 b)
    (next : ∀ i ∈ S.M, Funds (S.piece z i) q k (f (levels S.n))) :
    Funds S q (b+k) (price b B f l (levels S.n)) := by
  let v := f (levels S.n)
  let a := price b B f l (levels S.n)
  have bd : B ≤ a := by unfold a price; omega
  have va : v ≤ a := Nat.le_add_left _ _
  have finish (i) (hi : i ∈ S.M) :
      HasProgram univ (occurrences (fiber S.M z i)) q v v a 1 k :=
    HasProgram.grow (next i hi) le_rfl le_rfl va le_rfl le_rfl
  have whole := HasProgram.hierarchy adapted (r.grow bd le_rfl le_rfl le_rfl) finish
  exact whole.grow (by unfold price v; omega) (by unfold price v; omega) le_rfl le_rfl le_rfl

theorem spatial (next : Feasible Q) (pk : 0 < K) (b : ℕ) (pl : Poly l)
    (plan : ∀ q S, P q S → ∃ z : Finset S.label → R3,
      (∀ i ∈ S.M, ∀ w : Annuli b K,
        Sparse univ (w.record (occurrences S.M) z i) q (l (levels S.n)*levels S.n)) ∧
      ∀ i ∈ S.M, Represents (Q q) (S.piece z i)) : Feasible P := by
  obtain ⟨D,s⟩ := Spatial.packing R3 6
  obtain ⟨J,g⟩ := Spatial.packing R3 (4*K+2)
  obtain ⟨c,f,pf,w⟩ := next
  refine ⟨b*(J*2+1)+c,_,poly pf pl (b*(J*2+1)) (D*2+1),?_⟩
  intro q S h
  obtain ⟨z,test,child⟩ := plan q S h
  obtain ⟨p,adapted,⟨v⟩⟩ := Halving.adapted s S.positive z S.size
  obtain ⟨r⟩ := Path.spatial_program v pk g adapted (fun _ => filter_subset _ _) test
  exact step (l:=l) (f:=f) adapted r (fun i hi => at_rep (w q) (child i hi))

theorem ordered (next : Feasible Q) (b : ℕ) (pl : Poly l)
    (plan : ∀ q S, P q S → ∃ z : Finset S.label → ℤ,
      (∀ w : Blocks ℤ b, Sparse univ (w.record (occurrences S.M) z) q (l (levels S.n)*levels S.n)) ∧
      ∀ i ∈ S.M, Represents (Q q) (S.piece z i)) : Feasible P := by
  obtain ⟨c,f,pf,w⟩ := next
  refine ⟨b+c,_,poly pf pl b 4,?_⟩
  intro q S h
  obtain ⟨z,test,child⟩ := plan q S h
  obtain ⟨T,key,a,mem,small,full⟩ := key_space z S.size S.positive
  obtain ⟨p,eq,k,v⟩ := Ordered.hierarchy key mem (by decide : 0 < 4) (by decide : 2*2 ≤ 4)
  have adapted : Adapted p S.M z (levels S.n) :=
    ⟨by rwa [k],by rwa [eq],eq ▸ small.trans (levels_large _).le⟩
  obtain ⟨r⟩ := Path.ordered_program v adapted (fun _ => filter_subset _ _) test
  exact step (l:=l) (f:=f) adapted r (fun i hi => at_rep (w q) (child i hi))

theorem group (next : Feasible Q)
    (plan : ∀ q S, P q S → ∃ (x : Finset S.label → R3) (a : Finset S.label → ℝ),
      (∀ i ∈ S.M, 0 < a i) ∧
      ∀ (c : Finset S.label → ℕ × ℕ) i, i ∈ S.M →
      ∀ g, Grouping.Class (S.piece c i).M x a g → Q q (S.piece c i)) : Feasible P := by
  obtain ⟨D,pack⟩ := Spatial.packing R3 4000
  refine next.partition ((Poly.const (D*2+1)).mul Poly.var) ?_
  intro q S s
  obtain ⟨x,a,pos,good⟩ := plan q S s
  obtain ⟨g,c,G,bound⟩ := Grouping.grouping S.M x pos pack
  refine ⟨ℕ × ℕ,c,?_,fun i hi => represents (good c i hi g (G.restrict i))⟩
  convert bound.trans (Budget.groups_cost S.size _) using 1
  congr 2
  exact Subsingleton.elim _ _

theorem bands (next : Feasible Q) (K : ℝ) (b : ℕ) (pl : Poly l)
    (plan : ∀ q S, P q S → ∃ f : Finset S.label → ℝ, (∀ i ∈ S.M, 0 < f i) ∧
      (∀ B : Series S f b K, Sparse univ B.record q (l (levels S.n)*levels S.n)) ∧
      ∀ U, ∀ h : U ⊆ S.M, OneBand U f → Represents (Q q) (S.within U h)) :
    Feasible P := by
  obtain ⟨J,gap⟩ := pow_unbounded_of_one_lt K (by norm_num : (1:ℝ) < 2)
  have grouped : Feasible (fun q S => Solved.BandTest (Q q) q b (l (levels S.n)) K S) := by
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

theorem mesh (next : Feasible Q) (K : ℝ) (p : 0 < δ)
    (plan : ∀ q S, P q S → ∃ f : Finset S.label → R3,
      (∀ i ∈ S.M, ‖f i‖ ≤ K) ∧
      ∀ U, ∀ h : U ⊆ S.M, (∀ i ∈ U, ∀ j ∈ U, ‖f i-f j‖ < δ) →
        Represents (Q q) (S.within U h)) : Feasible P := by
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

theorem classify (η : ℝ) (next : Feasible (fun q S => P q S ∧ Classified η S))
    (sub : ∀ q S, P q S → ∀ U, ∀ h : U ⊆ S.M, P q (S.within U h)) : Feasible P := by
  refine next.fixed_partition 16 ?_
  intro q S s
  let f := fun (i : Finset S.label) (r : Fin (S.k+2)) =>
    decide (∃ x ∈ i, S.color x = r ∧ ‖S.Q i x‖ ≤ η*S.d i)
  refine ⟨_,f,(card_le_univ _).trans ?_,?_⟩
  · rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.add_le_add_right S.small 2)).trans
      (by decide)
  intro i _
  have mem : (S.piece f i).M ⊆ S.M := fun _ z => (mem_fiber.mp z).1
  refine represents ⟨sub q _ s _ mem,?_⟩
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


end Feasible

end Voronoi.Log
