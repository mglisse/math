import Voronoi.Axial.Track
import Voronoi.Exponent.AngularDecomposition

/-!
# Uniform continuous choice on four sites
-/

namespace Voronoi.Axial

open Exponent
open scoped Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : Frame E} {i j k l a b c d : Site E}
variable {u v w p q z X Y Z V : E}
variable {U m n x y s t r R D H J K L M A B C α β γ ε η θ τ σ δ ρ : ℝ}

open Set RealAlgebra

structure Query where
  f : Frame R3
  a : Site R3
  b : Site R3
  c : Site R3
  d : Site R3
  η : ℝ
  ε : ℝ
  J : ℝ

def Query.hit (s : Query) (t r x : ℝ) :=
  Hit s.f s.a s.b s.c s.d s.η s.ε t r x ∧ Limit s.J s.η s.ε t r x

theorem formula :
    (Context.line Query).next.next.formula
      (fun a z => a.hit z.1.1 z.1.2 z.2) := by
  let D := (Context.line Query).next.next
  have t := (Context.scalar_line Query).lift.lift
  have r := (Context.line Query).last.lift
  have x := (Context.line Query).next.last
  have ε := D.scalar_const Query.ε
  have η := D.scalar_const Query.η
  have bound := (ε.mul r).mul t
  have off (i : Query → Site R3) := (D.scalar_const (fun a => ‖(i a).p‖)).le bound
  have p := (((D.vector_const (fun a => a.f.N)).add
      ((D.vector_const (fun a => a.f.T)).smul t)).add
      ((D.vector_const (fun a => a.f.e)).smul x)).smul r
  have score (i : Query → Site R3) := p.score i
  have eq := (score Query.b).eq (score Query.a)
  have lc := (score Query.c).lt (score Query.a)
  have ld := (score Query.d).lt (score Query.a)
  have J := D.scalar_const Query.J
  have limit := (J.eq (D.scalar_const (fun _ => 0))).or
    (((r.mul x).abs_le J).and ((η.mul J).le bound))
  refine ((r.pos.and (((η.mul x).abs_le (ε.mul t)).and
    ((off Query.a).and ((off Query.b).and ((off Query.c).and
    (eq.and (lc.and ld))))))).and limit).congr ?_
  intro a z
  exact ⟨fun ⟨⟨p,h,l,r,c,e,g,k⟩,v⟩ => ⟨⟨p,h,l,r,c,e,g,k⟩,v⟩,
    fun ⟨h,v⟩ => ⟨⟨h.pos,h.width,h.pa,h.pb,h.pc,h.tie,h.lc,h.ld⟩,v⟩⟩

/-- All format bounds are independent of η and ε. -/
structure Format where
  m : ℕ
  one : 1 ≤ m
  decompose : ∀ a : Query, ∃ C : Finset ℝ, C.card ≤ m ∧
    ∀ u v : ℝ, 0 < u → (∀ z ∈ Icc u v, z ∉ C) →
      (∃ t ∈ Icc u v, ∃ r x, a.hit t r x) →
      ∃ Y W : ℝ → ℝ, Monomials.Piece Y (m:ℝ) m u v ∧ ContinuousOn W (Icc u v) ∧
        ∀ t ∈ Icc u v, a.hit t (Y t) (W t)

theorem exists_format : Nonempty Format := by
  obtain ⟨m,one,step⟩ := Context.balanced_choice (P:=Query.hit) formula (fun _ _ _ _ h => h.1.pos)
  exact ⟨m,one,step⟩

end
end Voronoi.Axial
