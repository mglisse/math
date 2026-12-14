import Voronoi.Lines

/-!
# Incidences captured by one point per feature and the listed points
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}


namespace Cell

variable [Fintype α] {C D : Cell L}

/-- A directed incidence. We include the diagonal. -/
def Touch (C D : Cell L) := ∃ x ∈ D.part, x ∈ closure C.part

/-- This includes the singleton case omitted from Charged. -/
structure Special (C : Cell L) (x : R3) : Prop where
  reached : x ∈ closure C.part
  listed : Listed L x
  wanted : Good L x → C.labels ≠ winners L x ∧ ∃ i ∈ C.labels, i ∈ repeated L x

theorem Special.charged (h : C.Special x) (q : 2 ≤ C.labels.card) :
    C.Charged x := ⟨q,h.reached,h.listed,h.wanted⟩

theorem common_move (lines : Distinct L) (w : Exact L T x) (q : Exact L T y)
    (n : 2 ≤ T.card) (a : Common L T x) (b : Common L T y)
    (g : C.labels.Nonempty) (m : x ∈ closure C.part) : y ∈ closure C.part := by
  obtain ⟨i,hi,j,hj,d⟩ := Finset.one_lt_card.mp n
  have p := lines.contact d (a i hi j hj) (b i hi j hj)
  have f : Normal L T (y-x) := by
    intro k hk
    have e : (L k).station x = (L k).station y := by
      have u := (a k hk i hi).trans (p.trans (b k hk i hi).symm)
      simpa only [Site.foot,Site.station_at] using congrArg (L k).station u
    rw [inner_sub_right]
    exact sub_eq_zero.mpr e.symm
  have z := translate_reached m g f w (by rwa [add_sub_cancel])
  rwa [add_sub_cancel] at z

variable [Nonempty α]

/-- At every other point of contact the incidence continues along
the full feature of the larger tie. -/
theorem open_touch (m : x ∈ closure C.part) (q : Exact L T x) (p : C.labels ≠ T)
    (b : ¬ Common L T x) (f : ¬ C.Special x) :
    ∀ᶠ z in 𝓝 x, Exact L T z → z ∈ closure C.part := by
  have sub := (C.weak_at m).subset q
  have single : C.labels ⊆ singles L T x := by
    intro i hi
    by_contra v
    have h : i ∈ repeated L x := by rw [repeated,winners_eq q]; exact mem_sdiff.mpr ⟨sub hi,v⟩
    have l : Listed L x := .inr (.inr ⟨by rwa [winners_eq q],i,h⟩)
    exact f ⟨m,l,fun _ => ⟨by rwa [winners_eq q],i,hi,h⟩⟩
  have ne := Finset.card_pos.mpr C.win.nonempty
  by_cases u : C.labels.card = 1
  · obtain ⟨i,a⟩ := Finset.card_eq_one.mp u
    have hi : i ∈ C.labels := by rw [a]; simp
    exact single_near a m q (sub hi) (mem_filter.mp (single hi)).2
  have n : 3 ≤ T.card := by
    have g := Finset.card_lt_card (show C.labels ⊂ T from
      ⟨sub,fun a => p (Finset.Subset.antisymm sub a)⟩)
    omega
  have cont : Continues L T x := by
    have e := winners_eq q
    by_cases v : Listed L x
    · by_contra t
      exact f ⟨m,v,fun g => False.elim (t (e ▸ g.2))⟩
    · rw [← e] at b n ⊢
      exact ((unlisted v n).resolve_left b).2
  have size : C.labels.card = 2 := by
    by_contra l
    obtain ⟨V,s,k⟩ := Finset.exists_subset_card_eq (show 3 ≤ C.labels.card by omega)
    have g := cont.win q (s.trans sub) (singles_triple q.tied (s.trans single) k)
    obtain ⟨y,e,a⟩ := mem_closure_iff_nhds.mp m _ g
    have r := C.exact_at a
    exact p (r.unique (e (sub_ties r.tied s)))
  obtain ⟨i,j,ne,e⟩ := Finset.card_eq_two.mp size
  have hi : i ∈ C.labels := by rw [e]; simp
  have hj : j ∈ C.labels := by rw [e]; simp
  obtain ⟨k,hk,h⟩ := Finset.not_subset.mp (show ¬ T ⊆ C.labels from
    fun a => p (Finset.Subset.antisymm sub a))
  have g : Incident L C.labels x := by
    rw [e]
    exact pair_incident cont q (sub hi) (sub hj) ne hk (fun r => h (r ▸ hi))
      (fun r => h (r ▸ hj)) (mem_filter.mp (single hi)).2 (mem_filter.mp (single hj)).2
  filter_upwards [C.inc m g] with y a w
  exact a.1 (fun _ hi => w.win (sub hi))

theorem sample_point (lines : Distinct L) (D : Cell L) :
    ∃ x ∈ D.part, ∀ C : Cell L, C.Touch D →
      x ∈ closure C.part ∨ ∃ y ∈ D.part, C.Special y := by
  obtain ⟨x,hx,f⟩ : ∃ x ∈ D.part,
      (∃ z ∈ D.part, Common L D.labels z) → Common L D.labels x := by
    by_cases q : ∃ z ∈ D.part, Common L D.labels z
    · obtain ⟨x,h,g⟩ := q
      exact ⟨x,h,fun _ => g⟩
    · exact ⟨_,D.inside,fun h => False.elim (q h)⟩
  refine ⟨x,hx,?_⟩
  rintro C ⟨y,hy,m⟩
  by_cases a : ∃ z ∈ D.part, C.Special z
  · exact .inr a
  left
  by_cases e : C.labels = D.labels
  · have g := C.closed m (by rw [e]; exact D.exact_at hy)
    exact (common g hy).symm ▸ subset_closure hx
  have n : 2 ≤ D.labels.card := by
    have r := Finset.card_pos.mpr C.win.nonempty
    have k := Finset.card_lt_card (show C.labels ⊂ D.labels from
      ⟨(C.weak_at m).subset (D.exact_at hy),
        fun s => e (Finset.Subset.antisymm ((C.weak_at m).subset (D.exact_at hy)) s)⟩)
    omega
  by_cases b : ∃ z ∈ D.part, z ∈ closure C.part ∧ Common L D.labels z
  · obtain ⟨z,u,h,v⟩ := b
    exact common_move lines (D.exact_at u) (D.exact_at hx) n v (f ⟨z,u,v⟩) C.win.nonempty h
  apply C.propagate D.pre m hy hx
  intro z hz h
  have v := open_touch h (D.exact_at hz) e (fun d => b ⟨z,hz,h,d⟩) (fun d => a ⟨z,hz,d⟩)
  exact v.mono fun _ k t => k (D.exact_at t)

end Cell

end Voronoi.Arbitrary
