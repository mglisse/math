import Voronoi.Exponent.ChangeUnits
import Voronoi.Exponent.SliceSteps

/-!
# Restricting to the two tested roles

The underlying stored pairs have a canonical order by label. Their
assignments to the two roles, and the geometric orders used later,
need not agree with this order.
-/

namespace Voronoi.Exponent

open Finset Count
open scoped Classical

variable {χ : Option ℕ}
variable {α E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {q l : ℕ}

namespace Plane.GraphImage

theorem extend {G : α → α → Prop} {V W : Finset α}
    (d : GraphImage G W ℂ) (active : ∀ i ∈ V, ∀ j ∈ V, G i j → i ∈ W ∧ j ∈ W) :
    Nonempty (GraphImage G V ℂ) := by
  refine ⟨d.place,d.arc,?_,?_⟩
  · intro i hi j hj g
    obtain ⟨a,b⟩ := active _ hi _ hj g
    exact d.path i a j b g
  · intro i hi j hj g x hx y hy t
    obtain ⟨a,b⟩ := active _ hi _ hj g
    obtain ⟨c,e⟩ := active _ hx _ hy t
    exact d.apart i a j b g x c y e t

end Plane.GraphImage

namespace Nearest.Sample

variable {S : Sample E χ} {i : Finset S.label} {x y : S.label}
variable {F : S.label → S.label → Prop}

structure Hit (S : Sample E χ) (i : Finset S.label) (x y : S.label) : Prop where
  mem : i ∈ S.M
  left : x ∈ i
  right : y ∈ i
  ne : x ≠ y

theorem hit (z : i ∈ occurrences S.M (x,y)) : S.Hit i x y := by
  obtain ⟨m,e⟩ := mem_occurrences.mp z
  obtain ⟨a,b,lt⟩ := mem_two.mp e
  exact ⟨m,a,b,lt.ne⟩

theorem Hit.symm (g : S.Hit i x y) : S.Hit i y x := ⟨g.mem,g.right,g.left,g.ne.symm⟩

theorem Hit.ne_color (g : S.Hit i x y) : S.color x ≠ S.color y :=
  fun p => g.ne (S.s.inj i g.mem g.left g.right p)

theorem Hit.tie (g : S.Hit i x y) : (S.L x).score (S.X i) = (S.L y).score (S.X i) :=
  (S.s.mark i g.mem).wins.tie g.left g.right

theorem Hit.strict {S : Sample E} {i : Finset S.label} {x y : S.label} (g : S.Hit i x y) {z : S.label}
    (roles : S.color z = S.color x ∨ S.color z = S.color y) (a : z ≠ x) (b : z ≠ y) :
    (S.L z).score (S.X i) < (S.L x).score (S.X i) :=
  (S.s.pair g.mem g.left g.right g.ne).2.2 z roles a b

theorem Hit.mem_of (g : S.Hit i x y) {z : S.label} (e : z = x ∨ z = y) : z ∈ i :=
  e.elim (fun h => h.symm ▸ g.left) fun h => h.symm ▸ g.right

def RolesAt (S : Sample E χ) (c d : Fin (S.k+2)) (F : S.label → S.label → Prop)
    (x y : S.label) : Prop := S.color x = c ∧ S.color y = d ∧ F x y

theorem by_roles (diff : ∀ ⦃x y⦄, F x y → S.color x ≠ S.color y)
    (test : ∀ c d, c ≠ d → Sparse univ (S.RolesAt c d F) q l) :
    Sparse univ F q (16*l) := by
  refine Sparse.finite (fun a : Fin (S.k+2) × Fin (S.k+2) => S.RolesAt a.1 a.2 F)
    ?_ (fun x y g => ⟨(S.color x,S.color y),rfl,rfl,g⟩) ?_
  · rw [Fintype.card_prod,Fintype.card_fin]
    have a : S.k+2 ≤ 4 := Nat.add_le_add_right S.small 2
    exact Nat.mul_le_mul a a
  · rintro ⟨c,d⟩
    by_cases ne : c = d
    · exact Sparse.empty fun _ _ g => diff g.2.2 (g.1.trans (ne.trans g.2.1.symm))
    · exact test c d ne

end Nearest.Sample

namespace LiftedSlice

/-- Uniform component count for the signed strict two-winner locus
on a bounded set of labels. This is the semialgebraic input of §3.1. -/
def Uniform (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (q N : ℕ) : Prop :=
  1 ≤ N ∧ ∀ {α : Type} (A : α → Site E), Nearest.Skew A →
    ∀ V : Finset α, V.card ≤ 9*q+6 → ∀ s, Components A V s N

theorem Win.symm {G : α → Site E} {V : Finset α} {s : α → Bool}
    {x y : α} {X : E} (g : Win G V s x y X) : Win G V s y x X :=
  ⟨g.right,g.left,g.diff.symm,g.tie.symm,fun _ hz a b =>
    (g.strict _ hz b a).trans_eq g.tie,g.second,g.first⟩

theorem side_exists (x : ℝ) : ∃ c : Bool, side c x := by
  rcases le_total 0 x with a|a
  · exact ⟨true,a⟩
  · exact ⟨false,a⟩

end LiftedSlice
end Voronoi.Exponent
