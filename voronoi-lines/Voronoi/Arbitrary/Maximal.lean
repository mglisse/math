import Voronoi.Arbitrary.Finiteness

/-!
# Largest ties in the closures of arbitrary features
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}

noncomputable def singles (L : α → Site R3) (T : Finset α) (x : R3) :=
  T.filter (Alone L T x)

theorem singles_sub : singles L T x ⊆ T := Finset.filter_subset _ _

theorem single_sep : Separate L (singles L T x) x :=
  separate_of_alone (fun _ m => (mem_filter.mp m).2) singles_sub

theorem singles_triple (h : x ∈ ties L T) (sub : U ⊆ singles L T x)
    (n : U.card = 3) : Triple L U x :=
  ⟨n,sub_ties h (sub.trans singles_sub),single_sep.mono sub⟩

def Rich (L : α → Site R3) (T : Finset α) (x : R3) :=
  3 ≤ (singles L T x).card ∧ T.card ≤ 2*(singles L T x).card

theorem Rich.three (h : Rich L T x) : 3 ≤ T.card :=
  h.1.trans (card_le_card singles_sub)

namespace Cell

variable {C D : Cell L}

structure Top (C : Cell L) (T : Finset α) (x : R3) : Prop where
  reached : x ∈ closure C.part
  wins : Exact L T x
  largest : ∀ U z, z ∈ closure C.part → Exact L U z → U.card ≤ T.card

theorem Top.subset (h : Top C T x) : C.labels ⊆ T :=
  (C.weak_at h.reached).subset h.wins

theorem Top.also [Fintype α] (h : Top C T x) (ne : C.labels.Nonempty)
    (a : y ∈ ties L T) (b : y ∈ closure C.part) : Top C T y := by
  obtain ⟨i,hi⟩ := ne
  have w := exact_winners L y
  have sub : T ⊆ winners L y :=
    fun j hj => (w j).mpr fun k => (C.weak_at b i hi k).trans_eq (a i (h.subset hi) j hj)
  have e := Finset.eq_of_subset_of_card_le sub (h.largest _ _ b w)
  exact ⟨b,e.symm ▸ w,h.largest⟩

theorem has_top [Fintype α] (C : Cell L) : ∃ T x, Top C T x := by
  obtain ⟨T,x,q⟩ := peak C.win
  exact ⟨T,x,by rw [C.part_eq]; exact q.reached,q.wins,
    fun U z h => q.largest U z (C.part_eq ▸ h)⟩

/-- All other nonsingleton components are paid for at a point or
by an unrestricted pair. -/
structure Kept (C : Cell L) : Prop where
  two : 2 ≤ C.labels.card
  rich : ∀ T x, Top C T x → Rich L T x
  curve : ∀ T x, Top C T x → Continues L T x
  alone : ∀ T x, Top C T x → C.labels ≠ T → C.labels ⊆ singles L T x

theorem Kept.ne (h : Kept C) : C.labels.Nonempty :=
  Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) h.two)

theorem Kept.proper [Fintype α] (h : Kept C) (q : Top C T x) (d : C.labels ≠ T) :
    C.labels.card = 2 ∧ Incident L C.labels x := by
  have a := h.alone _ _ q d
  have c := h.curve _ _ q
  have size : C.labels.card = 2 := by
    have two := h.two
    by_contra b
    obtain ⟨V,sub,n⟩ := Finset.exists_subset_card_eq (s:=C.labels)
      (n:=3) (by omega)
    have g := c.win q.wins (sub.trans q.subset) (singles_triple q.wins.tied (sub.trans a) n)
    obtain ⟨y,e,m⟩ := mem_closure_iff_nhds.mp q.reached _ g
    have w := C.exact_at m
    exact d (w.unique (e (sub_ties w.tied sub)))
  obtain ⟨i,j,ij,e⟩ := Finset.card_eq_two.mp size
  have hi : i ∈ C.labels := by rw [e]; simp
  have hj : j ∈ C.labels := by rw [e]; simp
  obtain ⟨k,hk,lk⟩ := Finset.not_subset.mp (show ¬ T ⊆ C.labels from
    fun b => d (Finset.Subset.antisymm q.subset b))
  have ne (l) (hl : l ∈ C.labels) : l ≠ k := fun f => lk (f ▸ hl)
  refine ⟨size,?_⟩
  rw [e]
  exact pair_incident c q.wins (q.subset hi) (q.subset hj) ij hk (ne i hi) (ne j hj)
    (mem_filter.mp (a hi)).2 (mem_filter.mp (a hj)).2

theorem Kept.unique [Fintype α] (h : Kept C) (q : Top C T x) (m : x ∈ closure D.part)
    (e : C.labels = D.labels) : C = D := by
  by_cases b : C.labels = T
  · have w : Exact L C.labels x := by rw [b]; exact q.wins
    exact common (C.closed q.reached w) (D.closed m (e ▸ w))
  exact common_limit q.reached m e (h.proper q b).2

theorem Kept.follow [Fintype α] (h : Kept C) (q : Top C T x) (sub : U ⊆ T)
    (j : JoinedIn {y | Triple L U y} x y) : Top C T y := by
  let W := {y | Triple L U y}
  let A := closure C.part ∩ ties L T
  have first : x ∈ A := ⟨q.reached,q.wins.tied⟩
  have step (z) (d : z ∈ W) (m : z ∈ A) :
      ∀ᶠ u in 𝓝 z, u ∈ W → u ∈ A := by
    have a := q.also h.ne m.2 m.1
    have g := (h.curve _ _ a).win a.wins sub d
    by_cases b : C.labels = T
    · have r : Exact L C.labels z := by rw [b]; exact a.wins
      have l := C.relative_open (C.closed m.1 r)
      rw [b] at l
      filter_upwards [g,l] with u hu e v
      have f := hu (show Triple L U u from v).equal
      exact ⟨subset_closure (e f),f.tied⟩
    · have near := C.inc m.1 (h.proper a b).2
      filter_upwards [g,near] with u hu e v
      have f := hu (show Triple L U u from v).equal
      exact ⟨e.1 (fun _ hi => f.win (q.subset hi)),f.tied⟩
  have closed : IsClosed A := by
    refine isClosed_closure.inter ?_
    simp only [ties,Set.setOf_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (score_cont _) (score_cont _)
  let R := Set.range j.somePath
  have inc : R ⊆ W := by rintro _ ⟨t,rfl⟩; exact j.somePath_mem _
  have g (z) (hz : z ∈ R) : ∀ᶠ u in 𝓝[R] z, (z ∈ A ↔ u ∈ A) := by
    by_cases e : z ∈ A
    · apply eventually_nhdsWithin_iff.mpr
      exact (step _ (inc hz) e).mono fun _ m v => iff_of_true e (m (inc v))
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (closed.isOpen_compl.mem_nhds e)] with _ b
      exact iff_of_false e b
  have last : y ∈ A := ((isPreconnected_range j.somePath.continuous).induction₂
    (fun z t => z ∈ A ↔ t ∈ A) g (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm)
    (show x ∈ R from ⟨0,j.somePath.source⟩) (show y ∈ R from ⟨1,j.somePath.target⟩)).mp first
  exact q.also h.ne last.2 last.1

end Cell

end Voronoi.Arbitrary
