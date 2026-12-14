import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Union
import Mathlib.Tactic

/-!
# Recovering a clique from one stored edge

This file formalizes the storage charge in §2 of EXPONENT.md. An edge is a
triple of a node, a tail and a head. The ancestor list includes the node
itself. There is no global compatibility requirement on the orientations
at different nodes. For each marked label set it suffices to be able to
choose a covering family of edges along a single path.
-/

namespace Voronoi.Exponent.Storage

variable {α ν : Type*} [DecidableEq α]

/-- From a set of known labels add a head accessible from a known tail. -/
def extend (out : α → Finset α) (S : Finset α) : Finset (Finset α) :=
  (S.biUnion out).image fun x => insert x S

/-- All label sets obtainable by the stated number of additions. -/
def generate (out : α → Finset α) (S : Finset α) : ℕ → Finset (Finset α)
  | 0 => {S}
  | n+1 => (generate out S n).biUnion (extend out)

/-- A node provides access to outgoing lists at every one of its ancestors. -/
def accessible (anc : ν → Finset ν) (out : ν → α → Finset α) (v : ν) (x : α) :
    Finset α :=
  (anc v).biUnion fun u => out u x

theorem union_card_le {ι β : Type*} [DecidableEq β] (t : Finset ι) (f : ι → Finset β)
    {B : ℕ} (h : ∀ i ∈ t, (f i).card ≤ B) :
    (t.biUnion f).card ≤ t.card * B := by
  calc
    _ ≤ ∑ i ∈ t, (f i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ t, B := Finset.sum_le_sum h
    _ = _ := by simp

theorem accessible_card (anc : ν → Finset ν) (out : ν → α → Finset α)
    {H D : ℕ} (ha : ∀ v, (anc v).card ≤ H) (ho : ∀ v x, (out v x).card ≤ D)
    (v : ν) (x : α) : (accessible anc out v x).card ≤ H * D :=
  (union_card_le (anc v) (fun u => out u x) (B := D) fun i _ => ho i x).trans
    (Nat.mul_le_mul_right _ (ha v))

theorem generated_size (out : α → Finset α) (S : Finset α)
    {n : ℕ} {T : Finset α} (h : T ∈ generate out S n) : T.card ≤ S.card + n := by
  induction n generalizing T with
  | zero =>
    simp [generate] at h
    simp [h]
  | succ n ih =>
    rw [generate] at h
    obtain ⟨U,hu,hT⟩ := Finset.mem_biUnion.mp h
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hT
    exact (Finset.card_insert_le x U).trans (Nat.add_le_add_right (ih hu) 1)

theorem generate_card (out : α → Finset α) (S : Finset α)
    {K B : ℕ} (hb : ∀ x, (out x).card ≤ B)
    (n : ℕ) (hk : S.card + n ≤ K) : (generate out S n).card ≤ (K * B)^n := by
  induction n with
  | zero => simp [generate]
  | succ n ih =>
    rw [generate, pow_succ]
    have bound : ∀ T ∈ generate out S n, (extend out T).card ≤ K * B := by
      intro T hT
      have hcard : T.card ≤ K := (generated_size out S hT).trans (by omega)
      exact Finset.card_image_le.trans
        ((union_card_le T out (B := B) fun x _ => hb x).trans
          (Nat.mul_le_mul_right _ hcard))
    exact (union_card_le _ _ bound).trans (Nat.mul_le_mul_right _ (ih (by omega)))

/-- Each pair of distinct surviving labels is represented in some orientation. -/
def Covers (A : Finset (ν × α × α)) (S : Finset α) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
    ∃ e ∈ A, (e.2.1 = x ∧ e.2.2 = y) ∨ (e.2.1 = y ∧ e.2.2 = x)

/-- Every edge on the chosen path has a valid orientation and lies in the clique.
Edges of equal depth must still have access to their common node. -/
def OnPath (anc : ν → Finset ν) (depth : ν → ℕ) (out : ν → α → Finset α)
    (A : Finset (ν × α × α)) (S : Finset α) : Prop :=
  (∀ e ∈ A, e.2.1 ∈ S ∧ e.2.2 ∈ S ∧ e.2.1 ≠ e.2.2 ∧ e.2.2 ∈ out e.1 e.2.1) ∧
  ∀ e ∈ A, ∀ f ∈ A, depth e.1 ≤ depth f.1 → e.1 ∈ anc f.1

omit [DecidableEq α] in
theorem contains_edge {A : Finset (ν × α × α)} {S : Finset α}
    (h : Covers A S) (hS : 1 < S.card) : A.Nonempty := by
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hS
  obtain ⟨e,he,_⟩ := h x hx y hy hxy
  exact ⟨e,he⟩

/-- Earlier edges of a marked clique can be decoded at every later
node. This formulation also covers moving outgoing lists on a time axis. -/
def Available {ι : Type*} [LinearOrder ι] (depth : ν → ι) (out : ν → α → Finset α)
    (A : Finset (ν × α × α)) (S : Finset α) : Prop :=
  (∀ e ∈ A, e.2.1 ∈ S ∧ e.2.2 ∈ S ∧ e.2.1 ≠ e.2.2) ∧
  ∀ e ∈ A, ∀ f ∈ A, depth e.1 ≤ depth f.1 → e.2.2 ∈ out f.1 e.2.1

theorem recover_available {ι : Type*} [LinearOrder ι] (depth : ν → ι)
    (out : ν → α → Finset α)
    (n : ℕ) (A : Finset (ν × α × α)) (S : Finset α)
    (hS : S.card = n + 2) (path : Available depth out A S) (cover : Covers A S) :
    ∃ e ∈ A, S ∈ generate (out e.1) {e.2.1,e.2.2} n := by
  induction n generalizing A S with
  | zero =>
    obtain ⟨e,he⟩ := contains_edge cover (by omega)
    obtain ⟨hx,hy,hne⟩ := path.1 e he
    have sub : ({e.2.1,e.2.2} : Finset α) ⊆ S := by
      intro x hx'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
      rcases hx' with rfl | rfl <;> assumption
    have eq := Finset.eq_of_subset_of_card_le sub (by simp [hS, hne])
    exact ⟨e,he,by simp [generate, eq]⟩
  | succ n ih =>
    obtain ⟨e,he,hmin⟩ := Finset.exists_min_image A (fun e => depth e.1)
      (contains_edge cover (by omega))
    obtain ⟨hx,hy,hne⟩ := path.1 e he
    let T := S.erase e.2.2
    let A' := A.filter fun f => f.2.1 ∈ T ∧ f.2.2 ∈ T
    have sub : A' ⊆ A := Finset.filter_subset _ _
    have hT : T.card = n+2 := by
      unfold T
      rw [Finset.card_erase_of_mem hy]
      omega
    have path' : Available depth out A' T := by
      constructor
      · intro f hf
        have h := (Finset.mem_filter.mp hf).2
        exact ⟨h.1,h.2,(path.1 f (sub hf)).2.2⟩
      · exact fun f hf g hg => path.2 f (sub hf) g (sub hg)
    have cover' : Covers A' T := by
      intro x hxt y hyt hxy
      obtain ⟨f,hf,hor⟩ := cover x (Finset.mem_of_mem_erase hxt)
        y (Finset.mem_of_mem_erase hyt) hxy
      refine ⟨f,Finset.mem_filter.mpr ⟨hf,?_⟩,hor⟩
      rcases hor with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rw [h₁,h₂] <;> exact ⟨by assumption,by assumption⟩
    obtain ⟨f,hf,hgen⟩ := ih A' T hT path' cover'
    have hanc : e.2.2 ∈ out f.1 e.2.1 := path.2 e he f (sub hf) (hmin _ (sub hf))
    have htail : e.2.1 ∈ T := Finset.mem_erase.mpr ⟨hne,hx⟩
    refine ⟨f,sub hf,?_⟩
    rw [generate]
    refine Finset.mem_biUnion.mpr ⟨T,hgen,?_⟩
    refine Finset.mem_image.mpr ⟨e.2.2,?_,Finset.insert_erase hy⟩
    exact Finset.mem_biUnion.mpr ⟨e.2.1,htail,hanc⟩/-- Deleting the head of the shallowest pair leaves a smaller clique.
The stored pair returned by induction has access to the deleted edge. -/
theorem recover (anc : ν → Finset ν) (depth : ν → ℕ) (out : ν → α → Finset α)
    (n : ℕ) (A : Finset (ν × α × α)) (S : Finset α)
    (hS : S.card = n + 2) (path : OnPath anc depth out A S) (cover : Covers A S) :
    ∃ e ∈ A, S ∈ generate (accessible anc out e.1) {e.2.1,e.2.2} n := by
  refine recover_available depth (accessible anc out) n A S hS ⟨?_,?_⟩ cover
  · intro e he
    obtain ⟨x,y,h,_⟩ := path.1 e he
    exact ⟨x,y,h⟩
  · intro e he f hf le
    exact Finset.mem_biUnion.mpr ⟨e.1,path.2 e he f hf le,(path.1 e he).2.2.2⟩

/-- The clique bound (4), for arbitrary size at least two. Each stored
copy, with its node recorded, pays at most (k H D)^(k-2) label sets. -/
theorem clique_charge (anc : ν → Finset ν) (depth : ν → ℕ) (out : ν → α → Finset α)
    (n H D : ℕ) (copies : Finset (ν × α × α)) (marks : Finset (Finset α))
    (ha : ∀ v, (anc v).card ≤ H) (ho : ∀ v x, (out v x).card ≤ D)
    (hm : ∀ S ∈ marks, S.card = n+2 ∧
      ∃ A ⊆ copies, OnPath anc depth out A S ∧ Covers A S) :
    marks.card ≤ copies.card * ((n+2) * (H * D))^n := by
  let sets (e : ν × α × α) := generate (accessible anc out e.1) {e.2.1,e.2.2} n
  have sub : marks ⊆ copies.biUnion sets := by
    intro S h
    obtain ⟨hS,A,hA,hp,hc⟩ := hm S h
    obtain ⟨e,he,hgen⟩ := recover anc depth out n A S hS hp hc
    exact Finset.mem_biUnion.mpr ⟨e,hA he,hgen⟩
  refine (Finset.card_le_card sub).trans (union_card_le _ _ ?_)
  intro e _
  refine generate_card _ _ (accessible_card anc out ha ho e.1) n ?_
  have h := Finset.card_insert_le e.2.1 ({e.2.2} : Finset α)
  rw [Finset.card_singleton] at h
  omega

section Orientation

/-- A low-degree vertex in every induced subgraph gives an orientation
of the same maximum outdegree. -/
theorem orient_low (E : α → α → Prop) [DecidableRel E]
    (symm : ∀ {i j}, E i j → E j i) (V : Finset α) (D : ℕ)
    (sparse : ∀ U ⊆ V, U.Nonempty → ∃ v ∈ U, (U.filter (E v)).card ≤ D) :
    ∃ out : α → Finset α, (∀ i, (out i).card ≤ D ∧ out i ⊆ V.filter (E i)) ∧
      ∀ i ∈ V, ∀ j ∈ V, E i j → j ∈ out i ∨ i ∈ out j := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with hv | hv
    · subst V
      exact ⟨fun _ => ∅,by simp⟩
    obtain ⟨v,hv,hd⟩ := sparse V (Finset.Subset.refl _) hv
    have sub := Finset.erase_subset v V
    obtain ⟨out,hout,hedge⟩ := ih (V.erase v) (Finset.erase_ssubset hv)
      (fun U hu => sparse U (hu.trans sub))
    refine ⟨fun i => if i = v then V.filter (E v) else out i,?_,?_⟩
    · intro i
      dsimp only
      split
      · next h =>
          subst i
          exact ⟨hd,Finset.Subset.refl _⟩
      · exact ⟨(hout i).1,(hout i).2.trans (Finset.filter_subset_filter _ sub)⟩
    · intro i hi j hj hij
      by_cases h : i = v
      · subst i
        exact Or.inl (by simp [hj,hij])
      by_cases g : j = v
      · subst j
        exact Or.inr (by simp [hi,symm hij])
      simp only [if_neg h, if_neg g]
      exact hedge _ (Finset.mem_erase.mpr ⟨h,hi⟩) _ (Finset.mem_erase.mpr ⟨g,hj⟩) hij

/-- A hereditary degree sum bound also suffices. -/
theorem orient (E : α → α → Prop) [DecidableRel E]
    (symm : ∀ {i j}, E i j → E j i) (V : Finset α) (D : ℕ)
    (sparse : ∀ U ⊆ V, (∑ i ∈ U, (U.filter (E i)).card) ≤ U.card * D) :
    ∃ out : α → Finset α, (∀ i, (out i).card ≤ D ∧ out i ⊆ V.filter (E i)) ∧
      ∀ i ∈ V, ∀ j ∈ V, E i j → j ∈ out i ∨ i ∈ out j := by
  apply orient_low E symm
  intro U sub ne
  have bound : (∑ i ∈ U, (U.filter (E i)).card) ≤ ∑ _i ∈ U, D := by
    simpa using sparse U sub
  exact Finset.exists_le_of_sum_le ne bound

end Orientation

section Replication

variable {β : Type*} [DecidableEq β]

/-- A pruned tree of stored copies of one pair. At a branching node one may
pass through at most R noninterior children with unchanged budget. Up to B
interior children consume one unit each on their respective paths. Another
B copies can be sent straight to terminal objects. Subsets and duplicated
subtrees are allowed. The first index is remaining depth, the second is
remaining interior budget. -/
inductive Replicates (B R : ℕ) : ℕ → ℕ → Finset β → Prop
  | stop {h r : ℕ} {S : Finset β} (size : S.card ≤ 1) : Replicates B R h r S
  | split {h r : ℕ} {S : Finset β} (ends : Finset β)
      (ordinary interior : Finset (Finset β))
      (cover : S ⊆ ends ∪ ordinary.biUnion id ∪ interior.biUnion id)
      (boundEnd : ends.card ≤ B) (boundOrd : ordinary.card ≤ R)
      (boundInt : interior.card ≤ B)
      (pass : ∀ T ∈ ordinary, Replicates B R h (r+1) T)
      (step : ∀ T ∈ interior, Replicates B R h r T) :
      Replicates B R (h+1) (r+1) S

/-- A quantitative version of (6) including the possible last step
to a singleton child at any depth. -/
theorem replication_bound {B R h r : ℕ} {S : Finset β}
    (hB : 0 < B) (tree : Replicates B R h r S) :
    S.card ≤ (R+2)^h * B^(r+1) := by
  induction tree with
  | @stop h r S size =>
    exact size.trans (Nat.one_le_of_lt (by positivity))
  | @split h r S ends ordinary interior cover boundEnd boundOrd boundInt _ _ ih₁ ih₂ =>
    have ord : (ordinary.biUnion id).card ≤ R * ((R+2)^h * B^(r+2)) :=
      (union_card_le ordinary id ih₁).trans (Nat.mul_le_mul_right _ boundOrd)
    have int : (interior.biUnion id).card ≤ B * ((R+2)^h * B^(r+1)) :=
      (union_card_le interior id ih₂).trans (Nat.mul_le_mul_right _ boundInt)
    have leaf : ends.card ≤ (R+2)^h * B^(r+2) := calc
      _ ≤ B := boundEnd
      _ ≤ B^(r+1) * B := Nat.le_mul_of_pos_left B (by positivity)
      _ = B^(r+2) := by rw [pow_succ B (r+1)]
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
    calc
      _ ≤ (ends ∪ ordinary.biUnion id ∪ interior.biUnion id).card := Finset.card_le_card cover
      _ ≤ ends.card + (ordinary.biUnion id).card + (interior.biUnion id).card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      _ ≤ (R+2)^h * B^(r+2) + R * ((R+2)^h * B^(r+2)) + B * ((R+2)^h * B^(r+1)) :=
        Nat.add_le_add (Nat.add_le_add leaf ord) int
      _ = _ := by ring

/-- An elementary composition rule. Terminal copies of a stage may
each feed a new stage of any kind satisfying the same cardinal bound. -/
theorem compose_bound {ι : Type*} {M N : ℕ} (T : Finset ι) (family : ι → Finset β)
    {S : Finset β} (cover : S ⊆ T.biUnion family) (hT : T.card ≤ M)
    (hF : ∀ i ∈ T, (family i).card ≤ N) : S.card ≤ M * N :=
  (Finset.card_le_card cover).trans ((union_card_le T family hF).trans
    (Nat.mul_le_mul_right _ hT))

end Replication

/-- Combining the pruned-tree count and the clique charge. The physical
pair index type is arbitrary. The same stored copies feed both bounds. -/
theorem count_marks {ι : Type*} [DecidableEq ν] (pairs : Finset ι)
    (family : ι → Finset (ν × α × α))
    (anc : ν → Finset ν) (depth : ν → ℕ) (out : ν → α → Finset α)
    (n H D B R h r : ℕ) (marks : Finset (Finset α))
    (hB : 0 < B) (tree : ∀ i ∈ pairs, Replicates B R h r (family i))
    (ha : ∀ v, (anc v).card ≤ H) (ho : ∀ v x, (out v x).card ≤ D)
    (hm : ∀ S ∈ marks, S.card = n+2 ∧
      ∃ A ⊆ pairs.biUnion family, OnPath anc depth out A S ∧ Covers A S) :
    marks.card ≤ pairs.card * ((R+2)^h * B^(r+1)) * ((n+2) * (H * D))^n := by
  refine (clique_charge anc depth out n H D _ marks ha ho hm).trans ?_
  exact Nat.mul_le_mul_right _ (union_card_le pairs family fun i hi =>
    replication_bound hB (tree i hi))

end Voronoi.Exponent.Storage
