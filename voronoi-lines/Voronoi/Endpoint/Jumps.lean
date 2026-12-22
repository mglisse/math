import Voronoi.Endpoint.Width

/-!
# Counting strict changes in both projections on a path
-/

namespace Voronoi.Endpoint

open Finset
open scoped Classical
noncomputable section

variable {ν β : Type} [PartialOrder ν] {u v w z : ν} {d b k R W : ℕ}

namespace Plot

variable {F G H : Plot ν} {s : Finset ν}
variable {f : Bool → ν → ℕ} {a : Bool}

def Ordered (f : Bool → ν → ℕ) := ∀ a, Monotone (f a)

def Jump (f : Bool → ν → ℕ) (u v : ν) := ∀ a, f a u < f a v

def History (F : Plot ν) (f : Bool → ν → ℕ) (u : ν) (s : Finset ν) :=
  (∀ v ∈ s, u < v ∧ v ≤ F.top u ∧ Jump f u v) ∧
  ∀ v ∈ s, ∀ w ∈ s, v < w → Jump f v w

def count (F : Plot ν) (f : Bool → ν → ℕ) (u : ν) :=
  (F.nodes.powerset.filter (F.History f u)).sup card

theorem attained (F : Plot ν) (f : Bool → ν → ℕ) (u : ν) :
    ∃ s, F.History f u s ∧ F.count f u = s.card := by
  have ne : (F.nodes.powerset.filter (F.History f u)).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [History]⟩⟩
  obtain ⟨s,h,e⟩ := exists_mem_eq_sup _ ne card
  exact ⟨s,(mem_filter.mp h).2,e⟩

theorem History.length (h : F.History f u s) (m : u ∈ F.nodes) :
    s.card ≤ F.count f u := by
  refine Finset.le_sup (mem_filter.mpr ⟨mem_powerset.mpr ?_,h⟩)
  intro v a
  obtain ⟨l,r,_⟩ := h.1 _ a
  exact (F.segment m l.le r).1

theorem earlier (ord : Ordered f) (m : u ∈ F.nodes) (l : u ≤ v) (r : v ≤ F.top u) :
    F.count f v ≤ F.count f u := by
  obtain ⟨s,h,e⟩ := F.attained f v
  rw [e]
  refine History.length (f := f) ⟨?_,h.2⟩ m
  intro w a
  obtain ⟨x,y,z⟩ := h.1 _ a
  exact ⟨l.trans_lt x,y.trans_eq (F.segment m l r).2,fun b => (ord b l).trans_lt (z b)⟩

theorem step (m : u ∈ F.nodes) (l : u ≤ v) (r : v ≤ F.top u) (j : Jump f u v) :
    F.count f v < F.count f u := by
  obtain ⟨s,h,e⟩ := F.attained f v
  have n : v ∉ s := fun a => lt_irrefl _ (h.1 _ a).1
  have d : u < v := lt_of_le_of_ne l (fun eq => (j false).ne (congrArg _ eq))
  have p : F.History f u (insert v s) := by
    constructor
    · intro w a
      rcases mem_insert.mp a with rfl|a
      · exact ⟨d,r,j⟩
      obtain ⟨x,y,z⟩ := h.1 _ a
      exact ⟨d.trans x,y.trans_eq (F.segment m l r).2,fun b => (j b).trans (z b)⟩
    · intro w a z c g
      rcases mem_insert.mp c with rfl|ca
      · rcases mem_insert.mp a with rfl|a
        · exact (lt_irrefl _ g).elim
        · exact (g.not_ge (h.1 _ a).1.le).elim
      rcases mem_insert.mp a with rfl|a
      · exact (h.1 _ ca).2.2
      · exact h.2 _ a _ ca g
  have v := p.length m
  rw [card_insert_of_notMem n] at v
  exact e.trans_lt v

theorem predecessor [IsWood ν] (m : u ∈ F.nodes) (p : k < F.count f u) :
    ∃ v, u < v ∧ v ≤ F.top u ∧ Jump f u v ∧ k ≤ F.count f v := by
  obtain ⟨s,h,e⟩ := F.attained f u
  obtain ⟨v,a⟩ := exists_minimal (s := s) (card_pos.mp (by omega))
  obtain ⟨l,r,j⟩ := h.1 _ a.1
  obtain ⟨mv,t⟩ := F.segment m l.le r
  have b : F.History f v (s.erase v) := by
    refine ⟨?_,fun _ y _ z => h.2 _ (mem_of_mem_erase y) _ (mem_of_mem_erase z)⟩
    intro w mw
    obtain ⟨d,c⟩ := mem_erase.mp mw
    obtain ⟨i,q,_⟩ := h.1 _ c
    have g : v < w := lt_of_le_of_ne ((IsWood.compare l.le i.le).elim id (a.2 c)) d.symm
    exact ⟨g,q.trans_eq t.symm,h.2 _ a.1 _ c g⟩
  refine ⟨v,l,r,j,le_trans ?_ (b.length mv)⟩
  rw [card_erase_of_mem a.1]
  omega

end Plot

end
end Voronoi.Endpoint
