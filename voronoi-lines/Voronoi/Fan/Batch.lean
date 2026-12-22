import Voronoi.Fan.Order

/-!
# Simultaneous realization of all successful pivot tests
-/

namespace Voronoi.Fan

open Finset Exponent Exponent.Nearest Arbitrary Set Filter
open scoped Classical Topology
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

def Test (L : α → Site R3) (T : Finset α) (x : R3) (j i : α) (w : R3) :=
  Exact L T x ∧ i ∈ T ∧ 0 < inner ℝ ((L i).residual x) w ∧
  ∃ k v, Edge L T x j k v ∧ i ≠ j ∧ i ≠ k ∧ ¬ Survives L {j,k,i} x

theorem Survives.restrict [Fintype α] (h : Survives B U x)
    (q : Exact L T x) (m : U ⊆ T) (eq : ∀ i ∈ T, B i = L i) : Survives L U x := by
  filter_upwards [h,outside_near q] with y H w u
  have t : y ∈ ties B U := by
    intro i hi j hj
    rw [eq _ (m hi),eq _ (m hj)]
    exact u i hi j hj
  intro i hi j
  by_cases b : j ∈ T
  · rw [← eq _ (m hi),← eq _ b]
    exact H t i hi j
  · exact (w _ (m hi) _ b).le

theorem Test.keep [Fintype α] (h : Test L T x j i w) (g : l ∉ T) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Test (travel L (one l w) t) T x j i w := by
  obtain ⟨q,mi,pos,k,v,u,ij,ik,f⟩ := h
  have c := (travel_near L (one l w)).prodMk_nhds (tendsto_const_nhds (x:=x))
  filter_upwards [c.eventually (outside_joint q)] with t near
  let B := travel L (one l w) t
  have eq (a : α) (m : a ∈ T) : B a = L a := fixed (fun e => g (e ▸ m))
  have tie : x ∈ ties B T := by
    intro a ma b mb
    rw [eq a ma,eq b mb]
    exact q.tie ma mb
  have e : Edge B T x j k v := by
    refine ⟨u.left,u.right,?_,u.nonzero,?_,?_⟩
    · rw [eq k u.right,eq j u.left]
      exact u.diff
    · rw [eq k u.right,eq j u.left]
      exact u.tangent
    · intro a m d b
      rw [eq a m,eq j u.left]
      exact u.exposes _ m d b
  have p : 0 < inner ℝ ((B i).residual x) w := by rw [eq i mi]; exact pos
  exact ⟨Exact.of_ties ⟨i,mi⟩ tie near,mi,p,k,v,e,ij,ik,
    fun z => f (z.restrict q (triple_sub u.left u.right mi) eq)⟩

variable [Fintype α] {γ : Type} [LinearOrder γ] {ρ : α → γ}
variable {A : Finset R3} {E : Finset (R3 × α)}

def Realized (A : Finset R3) (a : R3 × α) (B : α → Site R3) :=
  ∃ z ∈ patch A a.1, a.2 ∈ winners B z ∧ 4 ≤ (winners B z).card

theorem Test.found (h : Test L T x j i w) (A : Finset R3) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ B in 𝓝 (travel L (one i w) t), Realized A (x,j) B := by
  obtain ⟨q,mi,pos,k,v,u,ij,ik,f⟩ := h
  filter_upwards [u.pivot q mi ij ik pos f (patch_near A x)] with t g
  filter_upwards [g] with B r
  obtain ⟨z,m,l⟩ := r
  have a := Finset.card_lt_card l
  rw [triple_card u.ne.symm ij.symm ik.symm] at a
  exact ⟨z,m,l.1 (by simp),a⟩

def Hit (L : α → Site R3) (ρ : α → γ) (w : R3) (x : R3) (j : α) :=
  ∃ i, (∀ l ∈ winners L x, ρ i ≤ ρ l) ∧ Test L (winners L x) x j i w

theorem realize {P : (α → Site R3) → Prop} (order : Function.Injective ρ) (A : Finset R3)
    (success : ∀ a ∈ E, Hit L ρ w a.1 a.2) (p : ∀ᶠ B in 𝓝 L, P B) :
    ∃ B, Generic B ∧ P B ∧ ∀ a ∈ E, Realized A a B := by
  by_cases ne : Nonempty α
  · haveI := ne
    unfold Hit at success
    choose! i f g using success
    obtain ⟨B,h,b,done⟩ := simultaneous (w:=w) (i:=i) (T:=fun a => winners L a.1)
      (Ready:=fun a M => Test M (winners L a.1) a.1 a.2 (i a) w)
      (Done:=Realized A) order f (fun _ _ _ h _ m => h.keep m)
      (fun a _ _ h => h.found A) g p
    exact ⟨B,h,b,done⟩
  · obtain ⟨B,b,h⟩ := mem_closure_iff_nhds.mp (generic_dense L) _ p
    exact ⟨B,h,b,fun a _ => (ne ⟨a.2⟩).elim⟩

def Paid (A : Finset R3) (a : R3 × α) (C : Cell B) :=
  a.2 ∈ C.labels ∧ C.labels.card = 4 ∧ ∃ z ∈ patch A a.1, z ∈ C.part

/-- Charge a test to its first endpoint at a four-label vertex. The vertex
determines the original center and has only four possible first endpoints. -/
theorem success_count (pos : 1 ≤ Fintype.card α) (c : NearCost L G)
    (order : Function.Injective ρ) (sub : ∀ a ∈ E, a.1 ∈ A)
    (success : ∀ a ∈ E, Hit L ρ w a.1 a.2) : E.card ≤ G * (Fintype.card α)^2 * 4 := by
  obtain ⟨B,g,v,r⟩ := realize order A success (c (Function.Embedding.refl α) (extent A))
  let Y := vertices B (extent A)
  have b : Y.card ≤ G * (Fintype.card α)^2 := (v pos g).four
  refine le_trans (b:=Y.card*4) ?_ (Nat.mul_le_mul_right _ b)
  refine pay_flat (P:=Paid A) ?_ ?_
  · intro a ha
    obtain ⟨z,m,w,h⟩ := r a ha
    have e := exact_winners B z
    have b := (g.bound _ _ e).antisymm h
    exact ⟨Cell.of_win e,mem_filter.mpr ⟨mem_univ _,b,z,e.mem,m.1.trans (extent_le (sub _ ha))⟩,
      w,b,z,m,e.mem⟩
  intro C _
  by_cases f : C.labels.card = 4
  · rw [← f]
    refine Finset.card_le_card_of_injOn Prod.snd
      (fun a ha => (mem_filter.mp ha).2.1) ?_
    intro a ha b hb val
    obtain ⟨l,_,_,z,p,m⟩ := mem_filter.mp ha
    obtain ⟨u,_,_,y,q,n⟩ := mem_filter.mp hb
    exact Prod.ext (patch_eq (sub _ l) (sub _ u) p ((Cell.generic_four g f m n) ▸ q)) val
  · have eq : E.filter (fun a => Paid A a C) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun _ m => f (mem_filter.mp m).2.2.1
    simp [eq]

end
end Voronoi.Fan
