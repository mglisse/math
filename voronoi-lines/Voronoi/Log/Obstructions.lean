import Voronoi.Log.Panels

/-!
# The two ways in which the local tests rule out a bracketed central edge
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
open Set Nearest Local
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E} {G : TestGraph S q} {F : S.label → S.label → Prop}
variable {r s : Fin (S.k+2)} {x y : S.label} {z : G.edge} {C B : TestGraph S q → Prop}
variable {u : ℕ}

namespace Display

theorem close (D : Display (Has G)) (p : Site E → ℝ)
    (inj : InjOn (p ∘ G.sites) (↑(univ : Finset (G.I ⊕ G.J))))
    (no : NoAlternation G.links univ (p ∘ G.sites))
    (mid : D.Bracket (p ∘ S.L) (p ∘ S.L)) : False := by
  let f := p ∘ S.L
  have cmp {i j : G.I ⊕ G.J} (eq : f (G.label i) = f (G.label j)) : i = j := by
    refine inj (mem_univ i) (mem_univ j) ?_
    cases i <;> cases j <;> exact eq
  have left {e g : G.edge} {x y : S.label} (a : G.x e = x) (c : G.x g = y)
      (ne : x ≠ y) (le : f x ≤ f y) : f x < f y := by
    subst x y
    exact le.lt_of_ne fun eq => ne (congrArg G.label (cmp (i:=.inl (G.l e))
      (j:=.inl (G.l g)) eq))
  have right {e g : G.edge} {x y : S.label} (a : G.y e = x) (c : G.y g = y)
      (ne : x ≠ y) (le : f x ≤ f y) : f x < f y := by
    subst x y
    exact le.lt_of_ne fun eq => ne (congrArg G.label (cmp (i:=.inr (G.m e))
      (j:=.inr (G.m g)) eq))
  obtain ⟨cb,c,b⟩ := D.cb
  obtain ⟨ab,a,b'⟩ := D.ab
  obtain ⟨hb,h,b''⟩ := D.hb
  obtain ⟨cj,c',j⟩ := D.cj
  obtain ⟨cd,c'',d⟩ := D.cd
  have ne : f D.c ≠ f D.b := by
    rw [← c,← b]
    intro e
    cases cmp (i:=.inl (G.l cb)) (j:=.inr (G.m cb)) e
  have impossible (z t : G.edge)
      (ac : f (G.x z) < f (G.x t)) (cb : f (G.x t) < f (G.y z))
      (bd : f (G.y z) < f (G.y t)) : False :=
    no (.inl (G.l z)) (mem_univ _) (.inr (G.m z)) (mem_univ _)
      (.inl (G.l t)) (mem_univ _) (.inr (G.m t)) (mem_univ _)
      ⟨z,mem_univ _,.inl ⟨rfl,rfl⟩⟩ ⟨t,mem_univ _,.inl ⟨rfl,rfl⟩⟩ ac cb bd
  obtain ⟨ac,ch,jb,bd⟩ := mid
  rcases ne.lt_or_gt with lo|hi
  · exact impossible ab cd (by rw [a,c'']; exact left a c D.ac ac)
      (by rwa [c'',b']) (by rw [b',d]; exact right b d D.bd bd)
  · have g1 := right j b D.jb jb
    have g2 := left c h D.ch ch
    exact no (.inr (G.m cj)) (mem_univ _) (.inl (G.l cj)) (mem_univ _)
      (.inr (G.m hb)) (mem_univ _) (.inl (G.l hb)) (mem_univ _)
      ⟨cj,mem_univ _,.inr ⟨rfl,rfl⟩⟩ ⟨hb,mem_univ _,.inr ⟨rfl,rfl⟩⟩
      (show f (G.y cj) < f (G.y hb) by rwa [j,b''])
      (show f (G.y hb) < f (G.x cj) by rwa [b'',c'])
      (show f (G.x cj) < f (G.x hb) by rwa [c',h])

theorem far (D : Display (Has G)) (p : S.label → ℝ) (t : G.edge → ℝ)
    (forward : ∀ a b, G.x a ≠ G.x b → p (G.x a) ≤ p (G.x b) → t a ≤ t b)
    (stay : Comparisons.Consecutive G.edges t G.m)
    (low : p D.a ≤ p D.c) (high : p D.c ≤ p D.h) : False := by
  obtain ⟨ab,a,b⟩ := D.ab
  obtain ⟨hb,h,b'⟩ := D.hb
  obtain ⟨cd,c,d⟩ := D.cd
  have ac := forward ab cd (by rw [a,c]; exact D.ac) (by rwa [a,c])
  have ch := forward cd hb (by rw [c,h]; exact D.ch) (by rwa [c,h])
  have eq := stay ab (mem_univ _) cd (mem_univ _) hb (mem_univ _) ac ch
    (G.j.injective (b.trans b'.symm))
  exact D.bd (b.symm.trans ((congrArg G.j eq).trans d))

end Display

end Voronoi.Log
