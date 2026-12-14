import Voronoi.Arbitrary.Singleton

/-!
# A singleton cell at a boundary point
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}


theorem Alone.foot (w : Exact L T x) (hi : i ∈ T) (h : Alone L T x i) :
    Exact L {i} ((L i).foot x) := by
  by_contra b
  obtain ⟨j,ne,e⟩ := not_strict (foot_self (L i) x) b
  let t := (L j).station ((L i).foot x)
  have f : (L j).atStation t = (L i).foot x := e
  have g : ‖x-(L j).atStation t‖^2 = ‖(L i).residual x‖^2 := by rw [f]; rfl
  have d := (L j).closest x t
  rw [g,Site.distance,Site.distance] at d
  have m : j ∈ T := (w j).mpr fun k => by linarith only [w.win hi k,d]
  have p : ‖x-(L j).atStation t‖^2 = ‖(L j).residual x‖^2 := by
    rw [g,w.radius hi m]
  exact h j m ne.symm (f.symm.trans ((L j).eq_closest x t p))

namespace Cell

variable {C D : Cell L} {A : Finset (Cell L)}

theorem along_foot (a : C.labels = {i}) (m : y ∈ C.part) : (L i).foot y ∈ C.part := by
  let v := (L i).foot y - y
  have o : Normal L C.labels v := by
    rw [a]
    intro j hj
    rw [mem_singleton.mp hj,show v = -((L i).residual y) from (neg_sub _ _).symm,
      inner_neg_right,(L i).residual_orth,neg_zero]
  have e : y+v = (L i).foot y := add_sub_cancel _ _
  have g : Exact L C.labels (y+v) := by
    rw [a,e]
    exact strict_foot (a ▸ C.exact_at m)
  exact e ▸ translate_member m (by rw [a]; exact singleton_nonempty _) o g

theorem limit_foot (a : C.labels = {i}) (m : y ∈ closure C.part) :
    (L i).foot y ∈ closure C.part := by
  have f : Continuous (L i).foot := by unfold Site.foot Site.atStation Site.station; fun_prop
  exact closure_mono (Set.image_subset_iff.mpr (fun _ s => along_foot a s))
    (image_closure_subset_closure_image f (Set.mem_image_of_mem _ m))

theorem same_station (a : C.labels = {i}) (b : D.labels = {i})
    (m : x ∈ closure C.part) (h : (L i).station x = (L i).station D.rep) : C = D := by
  have p := limit_foot a m
  rw [Site.foot,h] at p
  have q := axis_point b
  exact common (C.closed p (by rw [a,← b]; exact D.exact_at q)) q

theorem station_left (a : C.labels = {i}) (b : D.labels = {i})
    (m : x ∈ closure C.part) (l : (L i).station D.rep ≤ (L i).station x)
    (u : (L i).station C.rep ≤ (L i).station D.rep) : C = D := by
  have c : Continuous (L i).station := by unfold Site.station; fun_prop
  obtain ⟨y,h,g⟩ := C.pre.closure.intermediate_value
    (subset_closure C.inside) m c.continuousOn ⟨u,l⟩
  exact same_station a b h g

theorem station_right (a : C.labels = {i}) (b : D.labels = {i})
    (m : x ∈ closure C.part) (l : (L i).station x ≤ (L i).station D.rep)
    (u : (L i).station D.rep ≤ (L i).station C.rep) : C = D := by
  have c : Continuous (L i).station := by unfold Site.station; fun_prop
  obtain ⟨y,h,g⟩ := C.pre.closure.intermediate_value
    m (subset_closure C.inside) c.continuousOn ⟨l,u⟩
  exact same_station a b h g

/-- At most one singleton component approaches from either side in station. -/
theorem one_at (h : ∀ C ∈ A, C.labels = {i} ∧ x ∈ closure C.part) : A.card ≤ 2 := by
  let t (C : Cell L) := (L i).station C.rep
  refine split_count (m:=1) (n:=1) (fun C _ => le_total (t C) ((L i).station x)) ?_ ?_
  · intro B s l
    apply Finset.card_le_one.mpr
    intro C hc D hd
    obtain ⟨a,m⟩ := h C (s hc)
    obtain ⟨b,n⟩ := h D (s hd)
    rcases le_total (t C) (t D) with p|p
    · exact station_left a b m (l D hd) p
    · exact (station_left b a n (l C hc) p).symm
  · intro B s l
    apply Finset.card_le_one.mpr
    intro C hc D hd
    obtain ⟨a,m⟩ := h C (s hc)
    obtain ⟨b,n⟩ := h D (s hd)
    rcases le_total (t D) (t C) with p|p
    · exact station_right a b m (l D hd) p
    · exact (station_right b a n (l C hc) p).symm

theorem singles_at (h : ∀ C ∈ A, (∃ i ∈ T, C.labels = {i}) ∧ x ∈ closure C.part) :
    A.card ≤ T.card * 2 := by
  refine pay_flat (P:=Cell.sole) (fun C m => (h C m).1) ?_
  intro i _
  exact one_at (i:=i) (x:=x) fun C m =>
    ⟨(mem_filter.mp m).2,(h C (mem_filter.mp m).1).2⟩

variable [Fintype α]

theorem from_axis (a : C.labels = {i}) (m : (L i).foot x ∈ C.part)
    (w : Weak L {i} x) : x ∈ closure C.part := by
  let v := (L i).residual x
  have e : (L i).foot x + v = x := add_sub_cancel _ _
  have g : Exact L {i} ((L i).foot x) := a ▸ C.exact_at m
  have o : Normal L {i} v := by
    intro j hj
    rw [mem_singleton.mp hj]
    exact (L i).residual_orth x
  exact e ▸ approaches (subset_closure m) (by rw [a]; exact singleton_nonempty _) o g (e.symm ▸ w)

theorem single_near (a : C.labels = {i}) (m : x ∈ closure C.part)
    (w : Exact L T x) (hi : i ∈ T) (alone : Alone L T x i) :
    ∀ᶠ z in 𝓝 x, Exact L T z → z ∈ closure C.part := by
  have own := alone.foot w hi
  have inner : (L i).foot x ∈ C.part := C.closed (limit_foot a m) (a.symm ▸ own)
  have f : Continuous (L i).foot := by unfold Site.foot Site.atStation Site.station; fun_prop
  filter_upwards [f.continuousAt.eventually (C.relative_open inner),
    f.continuousAt.eventually (outside_near own)] with z u h q
  refine from_axis a (u ?_) ?_
  · rw [a]
    apply Exact.of_ties (singleton_nonempty _) _ h
    intro j hj k hk
    rw [mem_singleton.mp hj,mem_singleton.mp hk]
  · intro j hj
    rw [mem_singleton.mp hj]
    exact q.win hi

end Cell

end Voronoi.Arbitrary
