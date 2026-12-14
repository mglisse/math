import Voronoi.Exponent.AnnularUniform
import Voronoi.Log.Display
import Voronoi.Exponent.SmallGraph

/-!
# Testing all displays, with auxiliary edges chosen on the full class
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {χ : Option ℕ}
variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
open Set Nearest Local
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {G : TestGraph S q} {F : S.label → S.label → Prop}
variable {r s : Fin (S.k+2)} {x y : S.label} {z : G.edge} {C B : TestGraph S q → Prop}
variable {u : ℕ}

abbrev Has (G : TestGraph S q) := G.Has

def Panel (C : TestGraph S q → Prop) (ι : Type) (k : ℕ) :=
  ∃ P Q : ι → S.label → ℝ, ∀ G, C G → ∀ D : Display (Has G), ∀ U : Finset ι,
    (∀ i ∈ U, D.Bracket (P i) (Q i)) → U.card ≤ k

namespace Panel

theorem mono (p : Panel C ι k) (s : ∀ ⦃W⦄, B W → C W) : Panel B ι k := by
  obtain ⟨P,Q,h⟩ := p
  exact ⟨P,Q,fun G g => h G (s g)⟩

theorem nonempty (p : ∀ G, C G → Panel C ι k) : Panel C ι k := by
  by_cases used : ∃ G, C G
  · obtain ⟨G,h⟩ := used
    exact p G h
  · exact ⟨fun _ _ => 0,fun _ _ => 0,fun G h => (used ⟨G,h⟩).elim⟩

def Restrict (F : S.label → S.label → Prop) (Z : Finset (S.label × S.label))
    (G : TestGraph S q) := (∀ e, F (G.x e) (G.y e)) ∧ ∀ z ∈ Z, Has G z.1 z.2

theorem sparse [Fintype ι] (roles : RoleGraph S F r s) (big : Middle.layers k ≤ Fintype.card ι)
    {Z : Finset (S.label × S.label)} (small : Z.card+5 ≤ 9*q+6)
    (test : ∀ z ∈ Z, F z.1 z.2) (p : Panel (Restrict (q:=q) (S:=S) F Z) ι k) :
    Sparse univ F u (Display.cost (Fintype.card ι)) := by
  obtain ⟨P,Q,h⟩ := p
  refine Display.sparse P Q (left:=fun x => S.color x = r)
    (fun _ _ g => ⟨(roles.color g).1,fun e => roles.diff (e.symm.trans (roles.color g).2)⟩)
    big ?_
  intro D U m
  let V := insert (D.c,D.b) (insert (D.a,D.b) (insert (D.h,D.b)
    (insert (D.c,D.j) (insert (D.c,D.d) Z))))
  have ne : V.Nonempty := ⟨_,mem_insert_self _ _⟩
  have cap : V.card ≤ 9*q+6 := by
    refine le_trans ?_ small
    unfold V
    iterate 5
      apply (card_insert_le ..).trans
      apply Nat.succ_le_succ
    exact le_rfl
  have check : ∀ z ∈ V, F z.1 z.2 := by
    intro z hz
    simp only [V,Finset.mem_insert] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|hz
    · exact D.cb
    · exact D.ab
    · exact D.hb
    · exact D.cj
    · exact D.cd
    · exact test _ hz
  obtain ⟨G,sub,all⟩ := TestGraph.make roles V ne cap check
  let d : Display (Has G) :=
    ⟨D.a,D.c,D.h,D.j,D.b,D.d,all (D.c,D.b) (by simp [V]),all (D.a,D.b) (by simp [V]),
      all (D.h,D.b) (by simp [V]),all (D.c,D.j) (by simp [V]),all (D.c,D.d) (by simp [V]),
      D.ac,D.ch,D.ah,D.jb,D.bd,D.jd⟩
  exact h G ⟨sub,fun z hz => all _ (by simp [V,hz])⟩ d U m

theorem anchored {n : ℕ} (roles : RoleGraph S F r s) (big : Middle.layers k ≤ n)
    (pin : F x y) (p : Panel (fun G : TestGraph S q =>
      (∀ e, F (G.x e) (G.y e)) ∧ Has G x y) (Fin n) k) :
    Sparse univ F u (Display.cost n) := by
  rw [← Fintype.card_fin n]
  refine sparse (Z:={(x,y)}) (q:=q) roles (by rwa [Fintype.card_fin]) (by simp)
    (by simpa using pin) (p.mono ?_)
  intro G g
  exact ⟨g.1,g.2 _ (mem_singleton_self _)⟩

end Panel

end Voronoi.Log
