import Voronoi.Arbitrary.Isolated

/-!
# Transferring strict ties in a random subfamily to generic line data
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}

noncomputable def sample (L : α → Site R3) (V : Finset α) : V → Site R3 :=
  fun i => L i

noncomputable def inside (V T : Finset α) := T.subtype (· ∈ V)

theorem inside_mem {a : ↥V} : a ∈ inside V T ↔ (a : α) ∈ T := Finset.mem_subtype

theorem inside_card (sub : T ⊆ V) : (inside V T).card = T.card := by
  rw [inside,Finset.card_subtype,Finset.filter_true_of_mem (fun _ m => sub m)]

theorem inside_inj (a : S ⊆ V) (b : T ⊆ V) (e : inside V S = inside V T) : S = T := by
  ext i
  by_cases q : i ∈ V
  · have g := Finset.ext_iff.mp e ⟨i,q⟩
    rwa [inside_mem,inside_mem] at g
  · exact iff_of_false (fun h => q (a h)) (fun h => q (b h))

theorem sample_exact (ne : S.Nonempty) (eq : V ∩ T = S) (h : x ∈ ties L S)
    (o : Outside L T x) : Exact (sample L V) (inside V S) x := by
  have sub : S ⊆ V := eq ▸ inter_subset_left
  obtain ⟨a,ma⟩ := ne
  refine Exact.of_ties ⟨⟨a,sub ma⟩,inside_mem.mpr ma⟩
    (fun i hi j hj => h i (inside_mem.mp hi) j (inside_mem.mp hj)) ?_
  intro i hi j hj
  have k := inside_mem.mp hi
  rw [← eq] at k
  apply o i (mem_inter.mp k).2 j
  intro m
  exact hj (inside_mem.mpr (eq ▸ mem_inter.mpr ⟨j.property,m⟩))

theorem sample_generic {P : (α → Site R3) → Prop} (V : Finset α)
    (h : ∀ᶠ B in 𝓝 L, P B) : ∃ B, Generic (sample B V) ∧ P B := by
  let ext (A : V → Site R3) (i : α) := if m : i ∈ V then A ⟨i,m⟩ else L i
  have e : ext (sample L V) = L := by funext i; simp [ext,sample]
  have c : Continuous ext := by
    refine continuous_pi fun i => ?_
    unfold ext
    split_ifs
    · exact continuous_apply _
    · exact continuous_const
  have p := c.continuousAt (x:=sample L V)
  rw [ContinuousAt,e] at p
  obtain ⟨A,q,g⟩ := mem_closure_iff_nhds.mp (generic_dense (sample L V)) _ (p.eventually h)
  have f : sample (ext A) V = A := by funext i; simp [sample,ext]
  exact ⟨ext A,f.symm ▸ (show Generic A from g),q⟩

theorem score_joint (i : α) :
    Continuous (fun z : (α → Site R3) × R3 => (z.1 i).score z.2) :=
  by
    unfold Site.score Site.station
    fun_prop

theorem outside_joint [Fintype α] (h : Exact L T x) :
    ∀ᶠ z : (α → Site R3) × R3 in 𝓝 (L,x), Outside z.1 T z.2 := by
  unfold Outside
  refine T.eventually_all.mpr fun i hi => eventually_all.mpr fun j => ?_
  by_cases hj : j ∈ T
  · exact Eventually.of_forall fun _ e => (e hj).elim
  · exact (((score_joint j).continuousAt (x:=(L,x))).eventually_lt
      (score_joint i).continuousAt (h.strict hi hj)).mono fun _ e _ => e

theorem triple_survives [Fintype α] (h : Exact L T x) (q : Triple L U x)
    (eq : V ∩ T = U) :
    ∀ᶠ B in 𝓝 L, ∃ y, Exact (sample B V) (inside V U) y := by
  obtain ⟨c⟩ := q.curve
  obtain ⟨r,p,g⟩ := c.near (P:=fun B y => Outside B T y) (outside_joint h)
  filter_upwards [g] with B m
  have f := m 0 ⟨(neg_neg_of_pos p).le,p.le⟩
  exact ⟨_,sample_exact (Finset.card_pos.mp (by rw [q.card]; decide)) eq f.1 f.2.1⟩

/-- The generic upper bound for use in sampling. -/
def GenericCost (n d : ℕ) :=
  ∀ {α : Type} [Fintype α], 1 ≤ Fintype.card α → Fintype.card α ≤ n →
    ∀ B : α → Site R3, Generic B → Fintype.card (Cell B) ≤ d * (Fintype.card α)^2

theorem GenericCost.pay {β : Type} {A : Finset β} (c : GenericCost n d)
    (l : V.card ≤ n) (p : V.Nonempty) (g : Generic (sample B V))
    {P : β → Cell (sample B V) → Prop}
    (has : ∀ a ∈ A, ∃ C, P a C) (inj : ∀ i ∈ A, ∀ j ∈ A, ∀ C, P i C → P j C → i = j) :
    A.card ≤ d * V.card^2 := by
  choose f h using fun i : A => has i i.property
  have b : Function.Injective f := by
    intro i j e
    exact Subtype.ext (inj i i.property j j.property _ (h i) (e.symm ▸ h j))
  have s := c (α:=↥V) (by simpa using card_pos.mpr p) (by simpa) _ g
  simpa using (Fintype.card_le_of_injective f b).trans s

theorem GenericCost.triples [Fintype α] {A : Finset (Finset α)}
    (c : GenericCost n d) (l : V.card ≤ n)
    (h : ∀ U ∈ A, ∃ T x, Exact L T x ∧ Triple L U x ∧ V ∩ T = U) :
    A.card ≤ d * V.card^2 := by
  have w : ∀ᶠ B in 𝓝 L, ∀ U ∈ A, ∃ y, Exact (sample B V) (inside V U) y := by
    refine A.eventually_all.mpr ?_
    intro U m
    obtain ⟨_,_,e,q,f⟩ := h U m
    exact triple_survives e q f
  obtain ⟨B,g,e⟩ := sample_generic V w
  have sub (U) (m : U ∈ A) : U ⊆ V := by
    obtain ⟨_,_,_,_,f⟩ := h U m
    rw [← f]
    exact inter_subset_left
  by_cases a : A.Nonempty
  · obtain ⟨U,hu⟩ := a
    obtain ⟨_,_,_,q,_⟩ := h U hu
    have ne : V.Nonempty :=
      (card_pos.mp (show 0 < U.card by rw [q.card]; decide)).mono (sub U hu)
    apply c.pay l ne g (P:=fun S C => C.labels = inside V S)
    · intro S m
      obtain ⟨_,k⟩ := e S m
      exact ⟨Cell.of_win k,rfl⟩
    · intro S m T t _ p r
      exact inside_inj (sub S m) (sub T t) (p.symm.trans r)
  · simp [Finset.not_nonempty_iff_eq_empty.mp a]

end Voronoi.Arbitrary
