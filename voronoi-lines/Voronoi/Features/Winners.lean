import Voronoi.Features.Three

/-!
# Winners, weak winners, ties and connected features
-/

namespace Voronoi.Exponent.Nearest

open Set Filter Finset
open scoped Classical Topology

variable {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L : α → Site E} {S T U : Finset α} {i j a b : α} {x y z : E}

/-- Domination of all outside labels by each label of T. -/
def Outside (L : α → Site E) (T : Finset α) (x : E) :=
  ∀ i ∈ T, ∀ j ∉ T, (L j).score x < (L i).score x

def ties (L : α → Site E) (T : Finset α) : Set E :=
  {x | ∀ i ∈ T, ∀ j ∈ T, (L i).score x = (L j).score x}

def Weak (L : α → Site E) (S : Finset α) (x : E) :=
  ∀ i ∈ S, ∀ j, (L j).score x ≤ (L i).score x

def region (L : α → Site E) (S : Finset α) : Set E := {x | Exact L S x}

def component (L : α → Site E) (S : Finset α) (x : E) := connectedComponentIn (region L S) x

/-- Count a feature once, with its exact label set and connected subset
of ambient space. No triangulation or compactification is involved. -/
def features (L : α → Site E) : Set (Finset α × Set E) :=
  {c | ∃ x, Exact L c.1 x ∧ c.2 = component L c.1 x}

theorem Exact.outside (h : Exact L T x) : Outside L T x := fun _ hi _ hj => h.strict hi hj
theorem Exact.tied (h : Exact L T x) : x ∈ ties L T := fun _ hi _ hj => h.tie hi hj
theorem Exact.weak (h : Exact L T x) : Weak L T x := fun _ hi => h.win hi
theorem Exact.mem (h : Exact L T x) : x ∈ component L T x :=
  mem_connectedComponentIn (F:=region L T) h

theorem member_exact (h : y ∈ component L S x) : Exact L S y :=
  connectedComponentIn_subset _ _ h

theorem Exact.of_ties (ne : T.Nonempty) (h : x ∈ ties L T) (g : Outside L T x) :
    Exact L T x := by
  intro i
  constructor
  · intro hi j
    by_cases hj : j ∈ T
    · exact (h j hj i hi).le
    · exact (g i hi j hj).le
  · intro p
    obtain ⟨j,hj⟩ := ne
    exact by_contra fun q => (g j hj i q).not_ge (p j)

theorem Weak.subset (h : Weak L S x) (g : Exact L T x) : S ⊆ T :=
  fun i hi => (g i).mpr (h i hi)

theorem Exact.unique (h : Exact L S x) (g : Exact L T x) : S = T :=
  Finset.Subset.antisymm (h.weak.subset g) (g.weak.subset h)

theorem weak_closure (h : y ∈ closure (component L S x)) : Weak L S y := by
  intro i hi j
  exact closure_minimal (t:={z | (L j).score z ≤ (L i).score z})
    (fun _ hz => (member_exact hz).win hi j)
    (isClosed_le (score_cont _) (score_cont _)) h

variable [Fintype α]

noncomputable def winners (L : α → Site E) (x : E) :=
  Finset.univ.filter fun i => ∀ j, (L j).score x ≤ (L i).score x

theorem exact_winners (L : α → Site E) (x : E) : Exact L (winners L x) x := by
  intro i
  simp [winners]

theorem Exact.nonempty [Nonempty α] (h : Exact L S x) : S.Nonempty := by
  obtain ⟨i,_,m⟩ := Finset.exists_max_image Finset.univ (fun j => (L j).score x)
    Finset.univ_nonempty
  exact ⟨i,(h i).mpr fun j => m j (Finset.mem_univ _)⟩

theorem outside_near (h : Exact L T x) : ∀ᶠ z in 𝓝 x, Outside L T z := by
  unfold Outside
  refine T.eventually_all.mpr ?_
  intro i hi
  refine eventually_all.mpr ?_
  intro j
  by_cases hj : j ∈ T
  · exact Eventually.of_forall fun _ e => (e hj).elim
  · exact ((score_cont (L j)).continuousAt.eventually_lt
      (score_cont (L i)).continuousAt (h.strict hi hj)).mono fun _ e _ => e

/-- These hypotheses are needed only at actual nearest ties. -/
structure Generic (L : α → Site E) : Prop where
  skew : Skew L
  bound : ∀ T x, Exact L T x → T.card ≤ 4
  transverse : ∀ T x, Exact L T x → T.card = 4 → Regular L T x

omit [Fintype α] in
theorem Generic.regular (g : Generic L) (h : Exact L T x) : Regular L T x := by
  have b := g.bound T x h
  by_cases e : T.card = 4
  · exact g.transverse T x h e
  · exact h.regular (by omega) fun _ _ _ _ d => g.skew.feet d x

end Voronoi.Exponent.Nearest
