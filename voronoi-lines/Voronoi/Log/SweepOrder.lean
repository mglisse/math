import Voronoi.Log.Ribbons

/-!
# Comparisons and cuts from families of pairwise tested paths
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}

structure Tracks (α : Type) where
  l : ℝ
  r : ℝ
  paths : α → α → Set (Ribbon l r)
  meet : ∀ ⦃e f a b⦄, a ∈ paths e f → b ∈ paths e f →
    ∃ H ∈ Set.Icc l r, ∃ y, a.Hits H y ∧ b.Hits H y
  sep : ∀ ⦃e f⦄, e ≠ f → ∀ ⦃a b⦄, a ∈ paths e f → b ∈ paths f e → a.Separate b

namespace Tracks

open Set Ribbon

variable {F : Tracks α} {e f : α} {x y : ℝ} {a b : Ribbon F.l F.r}

def values (F : Tracks α) (e f : α) : Set ℝ :=
  {z | ∃ a ∈ F.paths e f, a.Hits F.r z}

def all_lt (F : Tracks α) (e f : α) :=
  ∀ x ∈ F.values e f, ∀ y ∈ F.values f e, x < y

theorem all (F : Tracks α) (ne : e ≠ f)
    {a b : Ribbon F.l F.r} (ma : a ∈ F.paths e f) (mb : b ∈ F.paths f e)
    (lt : a.Before b) : F.all_lt e f := by
  rintro x ⟨p,hp,xp⟩ y ⟨q,hq,yq⟩
  obtain ⟨H,m,z,t,u⟩ := F.meet ma hp
  obtain ⟨J,n,r,v,w⟩ := F.meet mb hq
  have pq := (lt.change_left m t u (F.sep ne hp mb)).change_right n v w (F.sep ne hp hq)
  exact pq ⟨m.1.trans m.2,le_rfl⟩ xp yq

variable [LinearOrder α]

def before (F : Tracks α) (e f : α) :=
  if (F.values e f).Nonempty ∧ (F.values f e).Nonempty then F.all_lt e f else e < f

theorem consistent (m : x ∈ F.values e f) (n : y ∈ F.values f e) (h : F.before e f) :
    x < y := by
  rw [before,if_pos ⟨⟨_,m⟩,⟨_,n⟩⟩] at h
  exact h _ m _ n

theorem unequal (F : Tracks α) (e f : α) (h : F.before e f) : e ≠ f := by
  rintro rfl
  by_cases ne : (F.values e e).Nonempty
  · obtain ⟨x,hx⟩ := ne
    exact (lt_irrefl _) (consistent hx hx h)
  · simp [before,ne] at h

theorem reverse (F : Tracks α) (e f : α) (ne : e ≠ f) :
    F.before e f ↔ ¬ F.before f e := by
  by_cases ok : (F.values e f).Nonempty ∧ (F.values f e).Nonempty
  · obtain ⟨x,hx⟩ := ok.1
    obtain ⟨y,hy⟩ := ok.2
    refine ⟨fun h t => (consistent hx hy h).not_ge (consistent hy hx t).le,?_⟩
    rw [before,before,if_pos ok,if_pos ok.symm]
    obtain ⟨a,ma,_⟩ := hx
    obtain ⟨b,mb,_⟩ := hy
    intro h
    exact F.all ne ma mb ((F.sep ne ma mb).orient.resolve_right fun r => h (F.all ne.symm mb ma r))
  · have no : ¬((F.values f e).Nonempty ∧ (F.values e f).Nonempty) :=
      fun r => ok r.symm
    rw [before,before,if_neg ok,if_neg no,not_lt]
    exact lt_iff_le_not_ge.trans ⟨And.left,fun l => ⟨l,(lt_of_le_of_ne l ne).not_ge⟩⟩

noncomputable def cut (F : Tracks α) (p : α × α) : ℝ :=
  if F.before p.1 p.2 then sSup (F.values p.1 p.2) else sSup (F.values p.2 p.1)

theorem bound (m : x ∈ F.values e f) (n : y ∈ F.values f e) (h : F.before e f) :
    x ≤ sSup (F.values e f) ∧ sSup (F.values e f) ≤ y := by
  have top : ∀ z ∈ F.values e f, z ≤ y := fun _ hz => (consistent hz n h).le
  exact ⟨le_csSup ⟨y,top⟩ m,csSup_le ⟨_,m⟩ top⟩

theorem sides (m : x ∈ F.values e f) (n : y ∈ F.values f e) (ne : e ≠ f) :
    min x y ≤ F.cut (e,f) ∧ F.cut (e,f) ≤ max x y := by
  by_cases h : F.before e f
  · have lt := consistent m n h
    simpa [cut,h,min_eq_left lt.le,max_eq_right lt.le] using bound m n h
  · have g := (F.reverse f e ne.symm).mpr h
    have lt := consistent n m g
    simpa [cut,h,min_eq_right lt.le,max_eq_left lt.le] using bound n m g

variable [Fintype α] {R : ι → Tracks α} {S : Finset α} {i : ι} {z : α → ℝ}

noncomputable def data (R : ι → Tracks α) (size : (Fintype.card α)^2 ≤ 2^h) :
    Cut.Data α ι h where
  P i := (R i).before
  tournament := ⟨fun i => (R i).unequal,fun i => (R i).reverse⟩
  p i := (R i).cut
  A i := Finset.univ.image (R i).cut
  mem _ _ := Finset.mem_image_of_mem _ (mem_univ _)
  size _ := Finset.card_image_le.trans (by rw [card_univ,Fintype.card_prod,← sq]; exact size)

theorem realize (size : (Fintype.card α)^2 ≤ 2^h)
    (m : ∀ ⦃e f⦄, e ∈ S → f ∈ S → e ≠ f → z e ∈ (R i).values e f) :
    Cut.Realizes (data R size) S i z := by
  constructor
  · intro e f he hf p
    have ne := (R i).unequal e f p
    exact consistent (m he hf ne) (m hf he ne.symm) p
  · intro e f he hf ne
    exact sides (m he hf ne) (m hf he ne.symm) ne

end Tracks

end Voronoi.Log
