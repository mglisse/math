import Voronoi.Arbitrary.Subfamily

/-!
# A triple confined to an open set persists as a connected feature
-/

namespace Voronoi.Cubics

open Exponent Exponent.Nearest Arbitrary Set Filter
open scoped Classical Topology RealInnerProductSpace
noncomputable section

variable {α β : Type} {m n : ℕ} {a b c d t u v w x y z r R ε : ℝ}

variable {L B : α → Site R3} {S : Finset α} {U K : Set R3} {p : R3}

theorem no_tie_near (h : ¬ Weak L S p) :
    ∀ᶠ z : (α → Site R3) × R3 in 𝓝 (L,p), ¬ Weak z.1 S z.2 := by
  unfold Weak at h
  push Not at h
  obtain ⟨i,hi,j,e⟩ := h
  filter_upwards [((score_joint i).continuousAt (x:=(L,p))).eventually_lt
      (score_joint j).continuousAt e] with z g k
  exact g.not_ge (k i hi j)

/-- An open set with a compact enclosure on whose boundary even the weak
nearest-line conditions are impossible. -/
structure Protected (L : α → Site R3) (S : Finset α) (U : Set R3) : Prop where
  op : IsOpen U
  hit : ∃ p ∈ U, Exact L S p ∧ Triple L S p
  barrier : ∃ K : Set R3, IsCompact K ∧ U ⊆ K ∧ ∀ p ∈ K, Weak L S p → p ∈ U

variable [Fintype α]

theorem Protected.near (h : Protected L S U) :
    ∀ᶠ B in 𝓝 L, ∃ C : Cell B, C.labels = S ∧ C.part ⊆ U := by
  obtain ⟨p,hp,w,t⟩ := h.hit
  obtain ⟨K,hK,sub,bar⟩ := h.barrier
  have stable : ∀ᶠ B in 𝓝 L, ∀ q ∈ K \ U, ¬ Weak B S q := by
    refine (hK.diff h.op).eventually_forall_of_forall_eventually ?_
    intro q hq
    exact no_tie_near fun e => hq.2 (bar _ hq.1 e)
  obtain ⟨f⟩ := t.curve
  have into : ∀ᶠ z : (α → Site R3) × R3 in 𝓝 (L,p), z.2 ∈ U :=
    continuousAt_snd (h.op.mem_nhds hp)
  obtain ⟨r,hr,near⟩ := f.near (P:=fun B y => Outside B S y ∧ y ∈ U) ((outside_joint w).and into)
  filter_upwards [stable,near] with B closed hit
  have a := hit 0 ⟨(neg_neg_of_pos hr).le,hr.le⟩
  have win := Exact.of_ties (Finset.card_pos.mp (by rw [t.card]; decide)) a.1 a.2.1.1
  let C : Cell B := ⟨(S,component B S (f.Y B 0)), f.Y B 0,win,rfl⟩
  refine ⟨C,rfl,C.pre.subset_of_closure_inter_subset h.op ⟨_,win.mem,a.2.1.2⟩ ?_⟩
  intro q hq
  by_contra e
  exact closed _ ⟨closure_minimal sub hK.isClosed hq.1,e⟩ (C.exact_at hq.2).weak

/-- Different boxes may use the same set of labels when the boxes are disjoint. -/
theorem protected_family [Fintype β] {T : β → Finset α} {V : β → Set R3}
    (h : ∀ i, Protected L (T i) (V i))
    (distinct : ∀ i j, T i = T j → (V i ∩ V j).Nonempty → i = j) :
    ∃ B : α → Site R3, Generic B ∧ ∃ f : β → Cell B,
      Function.Injective f ∧ ∀ i, (f i).labels = T i := by
  have e := eventually_all.mpr fun i => (h i).near
  obtain ⟨B,f,g⟩ := mem_closure_iff_nhds.mp (generic_dense L) _ e
  change ∀ i, ∃ C : Cell B, C.labels = T i ∧ C.part ⊆ V i at f
  choose C eq sub using f
  have inj : Function.Injective C := by
    intro i j k
    refine distinct i j (by rw [← eq,← eq,k]) ⟨_,sub i (C i).inside,?_⟩
    rw [k]
    exact sub j (C j).inside
  exact ⟨B,g,C,inj,eq⟩

end
end Voronoi.Cubics
