import Voronoi.Log.Arms

/-!
# Order of two paths with nondecreasing first coordinate
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}

structure Ribbon (l r : ℝ) where
  level : ℝ → ℝ
  angle : ℝ → ℝ
  cont : Continuous level
  along : Continuous angle
  mono : MonotoneOn level (Set.Icc 0 1)
  first : level 0 ≤ l
  last : r ≤ level 1

namespace Ribbon

open Set
open scoped unitInterval

variable {l r H t y z : ℝ} {a b c d : Ribbon l r}

def Hits (a : Ribbon l r) (H y : ℝ) := ∃ s ∈ I, a.level s = H ∧ a.angle s = y

def Separate (a b : Ribbon l r) :=
  ∀ ⦃H y z⦄, H ∈ Set.Icc l r → a.Hits H y → b.Hits H z → y ≠ z

def Before (a b : Ribbon l r) :=
  ∀ ⦃H y z⦄, H ∈ Set.Icc l r → a.Hits H y → b.Hits H z → y < z

theorem hits (a : Ribbon l r) (mem : H ∈ Set.Icc l r) : ∃ y, a.Hits H y := by
  obtain ⟨s,m,t⟩ := intermediate_value_Icc zero_le_one a.cont.continuousOn
    (show H ∈ Set.Icc _ _ from ⟨a.first.trans mem.1,mem.2.trans a.last⟩)
  exact ⟨_,s,m,t,rfl⟩

theorem Separate.rev (h : Separate a b) : Separate b a :=
  fun _ _ _ p q z => (h p z q).symm

theorem Before.apart (h : Before a b) : Separate a b :=
  fun _ _ _ p q z => (h p q z).ne

def row (a : Ribbon l r) (H : ℝ) := {s ∈ I | a.level s = H}

theorem connected (a : Ribbon l r) (H : ℝ) : IsPreconnected (row a H) := by
  apply Set.OrdConnected.isPreconnected
  rw [Set.ordConnected_def]
  intro s hs t ht u hu
  have m : u ∈ I := ⟨hs.1.1.trans hu.1,hu.2.trans ht.1.2⟩
  exact ⟨m,le_antisymm ((a.mono m ht.1 hu.2).trans ht.2.le)
    (hs.2.ge.trans (a.mono hs.1 m hu.1))⟩

def lower (a b : Ribbon l r) : Set ℝ :=
  {H | ∃ y z, a.Hits H y ∧ b.Hits H z ∧ y ≤ z}

theorem closed (a b : Ribbon l r) : IsClosed (lower a b) := by
  let S := (I ×ˢ I) ∩ {p : ℝ × ℝ | a.level p.1 = b.level p.2 ∧
    a.angle p.1 ≤ b.angle p.2}
  have compact : IsCompact S := by
    refine (isCompact_Icc.prod isCompact_Icc).inter_right ?_
    exact (isClosed_eq (a.cont.comp continuous_fst) (b.cont.comp continuous_snd)).inter
      (isClosed_le (a.along.comp continuous_fst) (b.along.comp continuous_snd))
  have eq : lower a b = (fun p : ℝ × ℝ => a.level p.1) '' S := by
    apply Set.ext
    intro H
    constructor
    · rintro ⟨y,z,⟨s,ms,hs,rfl⟩,⟨t,mt,ht,rfl⟩,le⟩
      exact ⟨(s,t),⟨⟨ms,mt⟩,hs.trans ht.symm,le⟩,hs⟩
    · rintro ⟨⟨s,t⟩,⟨⟨ms,mt⟩,eq,le⟩,rfl⟩
      exact ⟨_,_,⟨s,ms,rfl,rfl⟩,⟨t,mt,eq.symm,rfl⟩,le⟩
  rw [eq]
  exact (compact.image (a.cont.comp continuous_fst)).isClosed

theorem Separate.exclusive (h : Separate a b) (mem : H ∈ Set.Icc l r)
    (l : H ∈ lower a b) (u : H ∈ lower b a) : False := by
  obtain ⟨_,_,⟨s,ms,hs,rfl⟩,⟨t,mt,ht,rfl⟩,le⟩ := l
  obtain ⟨_,_,⟨x,mx,hx,rfl⟩,⟨y,my,hy,rfl⟩,ge⟩ := u
  obtain ⟨p,hp,e⟩ := ((a.connected H).prod (b.connected H)).intermediate_value₂
    (a:=(s,t)) (b:=(y,x)) ⟨⟨ms,hs⟩,⟨mt,ht⟩⟩ ⟨⟨my,hy⟩,⟨mx,hx⟩⟩
    (a.along.comp continuous_fst).continuousOn
    (b.along.comp continuous_snd).continuousOn le ge
  exact h mem ⟨p.1,hp.1.1,hp.1.2,rfl⟩ ⟨p.2,hp.2.1,hp.2.2,rfl⟩ e

theorem Separate.strict (h : Separate a b) (sub : Set.Icc l r ⊆ lower a b) : Before a b := by
  intro H y z m s t
  exact lt_of_not_ge fun le => h.exclusive m (sub m) ⟨z,y,t,s,le⟩

theorem Separate.orient (h : Separate a b) : Before a b ∨ Before b a := by
  have sub : Set.Icc l r ⊆ lower a b ∪ lower b a := by
    intro H m
    obtain ⟨y,s⟩ := a.hits m
    obtain ⟨z,t⟩ := b.hits m
    exact (le_total y z).imp (fun d => ⟨y,z,s,t,d⟩) fun d => ⟨z,y,t,s,d⟩
  have empty : Set.Icc l r ∩ (lower a b ∩ lower b a) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ m => h.exclusive m.1 m.2.1 m.2.2
  exact ((isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_Icc)
    _ _ (closed a b) (closed b a) sub empty).imp h.strict h.rev.strict

theorem Before.change_left (p : Before a b) (m : H ∈ Set.Icc l r)
    (h : a.Hits H y) (k : c.Hits H y) (d : Separate c b) : Before c b := by
  obtain ⟨z,t⟩ := b.hits m
  exact d.orient.resolve_right fun f => (p m h t).not_ge (f m t k).le

theorem Before.change_right (p : Before a b) (m : H ∈ Set.Icc l r)
    (h : b.Hits H y) (k : c.Hits H y) (d : Separate a c) : Before a c := by
  obtain ⟨z,t⟩ := a.hits m
  exact d.orient.resolve_right fun f => (p m t h).not_ge (f m k t).le

end Ribbon

end Voronoi.Log
