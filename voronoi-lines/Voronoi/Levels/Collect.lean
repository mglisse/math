import Voronoi.Levels.Large
import Voronoi.Levels.Ordinary

/-!
# Choosing one level per listed point
-/

namespace Voronoi.Levels

open Exponent Exponent.Nearest Arbitrary Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v o : R3} {t r s : ℝ} {a b d m n G : ℕ}

variable {C : Cell L} {A : Finset (Cell L)}

variable [Fintype α] {W : Set R3} {P : Finset R3} {g : R3 → ℝ}

structure Sections (L : α → Site R3) (o : R3) (P : Finset R3) where
  area : R3 → Set R3
  level : R3 → ℝ
  valid : ∀ x ∈ P, Valid L o x P (area x)
  covers : ∀ x ∈ P, ∀ C, Start o x C → StartsHere L o x P (area x) (level x) C

theorem sections (r : ∀ x ∈ P, Ready L o x) (lines : Distinct L) :
    Nonempty (Sections L o P) := by
  have g (x) : ∃ W t, x ∈ P → Valid L o x P W ∧
      ∀ C, Start o x C → StartsHere L o x P W t C := by
    by_cases m : x ∈ P
    · obtain ⟨W,a,b⟩ := valid (r _ m) m lines
      have u : ∀ᶠ t in 𝓝[>] (H o x), ∀ C, Start o x C → StartsHere L o x P W t C :=
        eventually_all.mpr fun _ => eventually_all.mpr (b.charges a (r _ m) lines)
      obtain ⟨t,d⟩ := u.exists
      exact ⟨W,t,fun _ => ⟨b,d⟩⟩
    · exact ⟨Set.univ,0,fun h => (m h).elim⟩
  choose area level q using g
  exact ⟨area,level,fun x m => (q x m).1,fun x m => (q x m).2⟩

namespace Sections

variable (b : Sections L o P)

def Selected (b : Sections L o P) (a : R3 × R3) :=
  AtEnd L o a.1 P (b.area a.1) (b.level a.1) a.2

theorem selected_ends {Y : Finset (R3 × R3)} (h : ∀ a ∈ Y, b.Selected a) :
    Ends L P Y := by
  refine ⟨fun _ m => (h _ m).1,?_,?_⟩
  · rintro ⟨x,y⟩ m ⟨u,z⟩ n e U q a c
    change x = u at e
    subst u
    have d := h _ m
    have f := h _ n
    exact Prod.ext rfl ((b.valid x d.1.center).triples U q y d.2.1 z f.2.1
      (d.2.2.trans f.2.2.symm) (sub_ties (exact_winners _ _).tied a)
      (sub_ties (exact_winners _ _).tied c))
  · intro D sub x i j f
    by_cases ne : D.Nonempty
    · obtain ⟨a,m⟩ := ne
      have q : x ∈ P := (f a m).1 ▸ (h a (sub m)).1.center
      have u := (b.valid x q).pairs
      have inj : Set.InjOn Prod.snd (D : Set (R3 × R3)) :=
        fun p hp r hr e => Prod.ext ((f _ hp).1.trans (f _ hr).1.symm) e
      rw [← card_image_of_injOn inj]
      apply u i j (b.level x)
      intro y n
      obtain ⟨d,k,rfl⟩ := mem_image.mp n
      obtain ⟨t,r⟩ := f d k
      have z := h d (sub k)
      subst x
      exact ⟨z.2.1,z.2.2,z.1.sub,z.1.two,r⟩
    · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

def LargeAt (b : Sections L o P) (C : Cell L) :=
  ∃ x ∈ P, Start o x C ∧ ∃ y ∈ b.area x, H o y = b.level x ∧ Big L x y ∧ y ∈ C.part

def SmallAt (b : Sections L o P) (C : Cell L) :=
  ∃ a, b.Selected a ∧ a.2 ∈ closure C.part

theorem covers_all (m : x ∈ P) (h : Start o x C) : b.LargeAt C ∨ b.SmallAt C := by
  rcases b.covers x m C h with e|⟨y,c,d⟩
  · exact .inl ⟨x,m,h,e⟩
  · exact .inr ⟨(x,y),c,d⟩

theorem large_at (h : ∀ C ∈ A, b.LargeAt C) : A.card ≤ P.card := by
  refine pay_one (P:=fun C x => Start o x C ∧
    ∃ y ∈ b.area x, H o y = b.level x ∧ Big L x y ∧ y ∈ C.part) h ?_
  rintro C _ D _ x m ⟨c,y,a,l,s,u⟩ ⟨_,z,d,r,t,v⟩
  have e := (b.valid x m).unique c a d (l.trans r.symm) s t
  exact Cell.common u (e.symm ▸ v)

end Sections

end Voronoi.Levels
