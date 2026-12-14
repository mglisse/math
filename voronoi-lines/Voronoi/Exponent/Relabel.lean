import Voronoi.Exponent.PartitionStage

/-!
# Relabeling nodes and graph classes

At the end of one stage the next programs can have entirely
different node and code types at different leaves. Injective
relabeling into disjoint unions puts them on common types.
-/

namespace Voronoi.Exponent

open Finset
open scoped Classical

variable {α ι ν μ κ κ' : Type} {q h b B R L : ℕ}

theorem Layers.Model.edge [DecidableEq α] {G : α → α → Prop} {V : Finset α}
    (m : Model G V q) : ∃ x y, G x y := by
  obtain ⟨_,_,_,M,s,e,_⟩ := m
  obtain ⟨f,hf⟩ := card_pos.mp (by omega : 0 < M.card)
  exact ⟨_,_,(s.mem f hf).2.2⟩

namespace Count

variable {V : Finset α} {A : α × α → Finset ι} {p : Traces ι ν}

def Traces.rename (p : Traces ι ν) (f : ν ↪ μ) : Traces ι μ where
  node t i := f (p.node t i)
  earlier h e := congrArg f (p.earlier h (f.injective e))
  root := f p.root
  start i := congrArg f (p.start i)

noncomputable def Traces.decode (p : Traces ι ν) (f : ν ↪ μ) (v : μ) : ν :=
  if g : ∃ u, f u = v then g.choose else p.root

theorem Traces.decode_apply (p : Traces ι ν) (f : ν ↪ μ) (u : ν) :
    p.decode f (f u) = u := by
  have g : ∃ v, f v = f u := ⟨u,rfl⟩
  rw [decode,dif_pos g]
  exact f.injective g.choose_spec

noncomputable def Stage.rename {S : Finset ι} (s : Stage p S h B R b) (f : ν ↪ μ) :
    Stage (p.rename f) S h B R b where
  stop := s.stop
  paid := s.paid
  depth := s.depth
  cost := s.cost
  next := by
    intro t v
    obtain ⟨U,W,e,d,step⟩ := s.next t (p.decode f v)
    refine ⟨U.image f,W.image f,card_image_le.trans e,card_image_le.trans d,?_⟩
    intro i hi lt eq
    have old : p.node t i = p.decode f v := eq ▸ (p.decode_apply f _).symm
    exact (step i hi lt old).imp (mem_image_of_mem f) fun ⟨a,c⟩ => ⟨mem_image_of_mem f a,c⟩

namespace Program

variable [DecidableEq α]
variable (r : Program V A p κ q h L B R b) (f : ν ↪ μ) (g : κ ↪ κ')

def expand (u : ℕ × μ) (c : κ') (x y : α) : Prop :=
  ∃ a : κ, g a = c ∧ r.G (u.1,p.decode f u.2) a x y

theorem expand_eq (u : ℕ × μ) (a : κ) :
    r.expand f g u (g a) = r.G (u.1,p.decode f u.2) a := by
  funext x y
  exact propext ⟨fun ⟨c,e,h⟩ => g.injective e ▸ h,fun h => ⟨a,rfl,h⟩⟩

noncomputable def rename : Program V A (p.rename f) κ' q h L B R b where
  route e := (r.route e).rename f
  G := r.expand f g
  available u x := (r.available (u.1,p.decode f u.2) x).image g
  classes := by
    constructor
    · intro u c
      constructor
      · rintro x y ⟨a,e,h⟩
        exact ⟨a,e,(r.classes.graph _ a).1 h⟩
      · rintro x ⟨a,_,h⟩
        exact (r.classes.graph _ a).2 _ h
    · intro u c m
      obtain ⟨x,y,a,rfl,_⟩ := m.edge
      rw [r.expand_eq] at m
      exact r.classes.excluded _ _ m
    · intro u x
      exact card_image_le.trans (r.classes.budget _ x)
    · rintro u c x y ⟨a,rfl,h⟩
      exact mem_image_of_mem g (r.classes.active _ _ _ _ h)
  listed := by
    intro e i hi lt
    obtain ⟨a,edge⟩ := r.listed e i hi lt
    refine ⟨g a,a,rfl,?_⟩
    change r.G ((r.route e).stop i,p.decode f (f (p.node ((r.route e).stop i) i))) a _ _
    rw [p.decode_apply]
    exact edge

theorem rename_finished (fin : r.Finished) : (r.rename f g).Finished := fin

end Program
end Count
end Voronoi.Exponent
