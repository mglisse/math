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
    ∀ᶠ B in 𝓝 L, ∃ y, ‖y‖ ≤ ‖x‖+1 ∧ Exact (sample B V) (inside V U) y := by
  obtain ⟨c⟩ := q.curve
  have l : ∀ᶠ z : (α → Site R3) × R3 in 𝓝 (L,x), ‖z.2‖ ≤ ‖x‖+1 :=
    (continuous_snd.norm.continuousAt.eventually_lt continuousAt_const
      (lt_add_one ‖x‖)).mono fun _ e => e.le
  obtain ⟨r,p,g⟩ := c.near (P:=fun B y => Outside B T y ∧ ‖y‖ ≤ ‖x‖+1) ((outside_joint h).and l)
  filter_upwards [g] with B m
  have f := m 0 ⟨(neg_neg_of_pos p).le,p.le⟩
  exact ⟨_,f.2.1.2,sample_exact (Finset.card_pos.mp (by rw [q.card]; decide)) eq f.1 f.2.1.1⟩

/-- The generic upper bound for use in sampling. -/
def GenericCost (n d : ℕ) :=
  ∀ {α : Type} [Fintype α], 1 ≤ Fintype.card α → Fintype.card α ≤ n →
    ∀ B : α → Site R3, Generic B → Fintype.card (Cell B) ≤ d * (Fintype.card α)^2

/-- A radius large enough for a neighborhood of each of finitely many
centers. This set of centers is fixed before the perturbation. -/
noncomputable def extent (A : Finset R3) := (∑ x ∈ A, ‖x‖) + 1

theorem extent_le {A : Finset R3} (m : x ∈ A) : ‖x‖+1 ≤ extent A :=
  add_le_add_left (Finset.single_le_sum (f:=fun a => ‖a‖) (fun _ _ => norm_nonneg _) m) _

/-- Count four-way vertices in a fixed ball, one connected feature per vertex. -/
noncomputable def vertices [Fintype α] (L : α → Site R3) (R : ℝ) :=
  Finset.univ.filter fun C : Cell L => C.labels.card = 4 ∧ ∃ x ∈ C.part, ‖x‖ ≤ R

/-- Triple *sets* and four-way *features* are the only two generic inputs.
Their witnesses need only lie in an arbitrarily large fixed ball. -/
structure Inside [Fintype α] (L : α → Site R3) (R : ℝ) (D : ℕ) : Prop where
  three : ∀ M : Finset (Finset α),
    (∀ S ∈ M, S.card = 3 ∧ ∃ x, ‖x‖ ≤ R ∧ Exact L S x) → M.card ≤ D
  four : (vertices L R).card ≤ D

theorem Inside.of_cells [Fintype α] (R : ℝ) (c : Fintype.card (Cell L) ≤ d) :
    Inside L R d := by
  refine ⟨?_,(card_le_univ _).trans c⟩
  intro M h
  have sub : M ⊆ (Finset.univ : Finset (Cell L)).image Cell.labels := by
    intro S m
    obtain ⟨_,_,_,e⟩ := h _ m
    exact mem_image.mpr ⟨Cell.of_win e,mem_univ _,rfl⟩
  exact (Finset.card_le_card sub).trans (card_image_le.trans (card_univ.trans_le c))

/-- Fix the subset and the radius before choosing a neighborhood. -/
def NearCost (L : α → Site R3) (d : ℕ) :=
  ∀ {ι : Type} [Fintype ι] (f : ι ↪ α) (R : ℝ), ∀ᶠ B in 𝓝 L,
    1 ≤ Fintype.card ι → Generic (B ∘ f) →
      Inside (B ∘ f) R (d * (Fintype.card ι)^2)

theorem GenericCost.near [Fintype α] (c : GenericCost (Fintype.card α) d) (L : α → Site R3) :
    NearCost L d :=
  fun {_} [_] f R => Eventually.of_forall fun _ p g =>
    Inside.of_cells R (c p (Fintype.card_le_of_injective f f.injective) _ g)

/-- Select the perturbation in the neighborhood where the estimate holds. -/
theorem NearCost.select (c : NearCost L d) (V : Finset α) (R : ℝ)
    {P : (α → Site R3) → Prop} (h : ∀ᶠ B in 𝓝 L, P B) :
    ∃ B, Generic (sample B V) ∧ P B ∧
      (V.Nonempty → Inside (sample B V) R (d * V.card^2)) := by
  have a := c (ι:=↥V) ⟨Subtype.val,Subtype.val_injective⟩ R
  obtain ⟨B,g,b,z⟩ := sample_generic V (h.and a)
  refine ⟨B,g,b,fun p => ?_⟩
  simpa only [Fintype.card_coe] using z (by simpa using card_pos.mpr p) g

theorem NearCost.triples [Fintype α] {A : Finset (Finset α)}
    (c : NearCost L d)
    (h : ∀ U ∈ A, ∃ T x, Exact L T x ∧ Triple L U x ∧ V ∩ T = U) :
    A.card ≤ d * V.card^2 := by
  choose! T X e q f using h
  let R := extent (A.image X)
  have w : ∀ᶠ B in 𝓝 L, ∀ U ∈ A, ∃ y, ‖y‖ ≤ R ∧ Exact (sample B V) (inside V U) y := by
    refine A.eventually_all.mpr ?_
    intro U m
    filter_upwards [triple_survives (e U m) (q U m) (f U m)] with B p
    obtain ⟨y,r,z⟩ := p
    exact ⟨y,r.trans (extent_le (mem_image_of_mem X m)),z⟩
  obtain ⟨B,_,u,v⟩ := c.select V R w
  have sub (U) (m : U ∈ A) : U ⊆ V := f _ m ▸ inter_subset_left
  by_cases a : A.Nonempty
  · obtain ⟨U,hu⟩ := a
    have ne : V.Nonempty :=
      (card_pos.mp (show 0 < U.card by rw [(q U hu).card]; decide)).mono (sub U hu)
    have inj : Set.InjOn (inside V) (A : Set (Finset α)) :=
      fun S m T t => inside_inj (sub S m) (sub T t)
    rw [← card_image_of_injOn inj]
    apply (v ne).three
    intro S m
    obtain ⟨W,t,rfl⟩ := mem_image.mp m
    exact ⟨(inside_card (sub W t)).trans (q W t).card,u W t⟩
  · simp [Finset.not_nonempty_iff_eq_empty.mp a]

end Voronoi.Arbitrary
