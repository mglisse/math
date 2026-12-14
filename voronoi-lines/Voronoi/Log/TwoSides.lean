import Voronoi.Log.SweepOrder

/-!
# An order with two noninterleaving families of stars
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}

namespace Tracks

open Set
open scoped ComplexConjugate

/-- At one layer, take only the edges in the tested subset. The
images may have several distinct crossings of the real axis. -/
structure Drawing (F : Tracks α) (S : Finset α) (v w : α → β) where
  vertex : β → ℂ
  region : α → Set ℂ
  bridge : ∀ e ∈ S, JoinedIn (region e) (vertex (v e)) (vertex (w e))
  up : ∀ e ∈ S, 0 ≤ (vertex (v e)).im
  down : ∀ e ∈ S, (vertex (w e)).im ≤ 0
  side : ∀ e ∈ S, ∀ f ∈ S, ∀ p ∈ region e, p ∈ region f →
    (0 ≤ p.im → v e = v f) ∧ (p.im ≤ 0 → w e = w f)
  order : ∀ e ∈ S, ∀ f ∈ S, e ≠ f → ∀ p ∈ region e, p.im = 0 → p.re ∈ F.values e f

variable {F : Tracks α} {S : Finset α} {v w : α → β}
variable [LinearOrder α]

theorem Drawing.success (d : Drawing F S v w) :
    ∃ z : α → ℝ, (∀ ⦃e f⦄, e ∈ S → f ∈ S → e ≠ f → z e ∈ F.values e f) ∧
      Cut.Nested v S z ∧ Cut.Nested w S z := by
  have avail (e : α) : ∃ t, ∀ f, e ∈ S → f ∈ S → e ≠ f → t ∈ F.values e f := by
    by_cases m : e ∈ S
    · obtain ⟨p,hp,u,_⟩ := Boundary.first_zero (d.bridge _ m) (d.up _ m) (d.down _ m)
      exact ⟨p.re,fun f _ hf ne => d.order _ m f hf ne p hp u⟩
    · exact ⟨0,fun _ h => (m h).elim⟩
  choose z hit using avail
  have order (e) (he : e ∈ S) (f) (hf : f ∈ S) (lt : z e < z f)
      (a) (ha : a ∈ d.region e) (b) (hb : b ∈ d.region f) (ra : a.im = 0) (rb : b.im = 0) :
      a.re < b.re := by
    have ne : e ≠ f := fun eq => lt.ne (congrArg z eq)
    have first : F.before e f :=
      (F.reverse e f ne).mpr fun h =>
        lt.not_ge (consistent (hit _ _ hf he ne.symm) (hit _ _ he hf ne) h).le
    exact consistent (d.order _ he _ hf ne a ha ra) (d.order _ hf _ he ne.symm b hb rb) first
  refine ⟨z,fun e f => hit e f,?_,?_⟩
  · exact Boundary.nested d.region v z d.vertex (fun e he =>
      ⟨d.up _ he,_,d.down _ he,d.bridge _ he⟩) (fun e he f hf p a b =>
        (d.side e he f hf p a b).1) order
  · refine Boundary.nested (fun e => conj '' d.region e) w z (fun x => conj (d.vertex x))
      ?_ ?_ ?_
    · intro e he
      exact ⟨by simpa using d.down e he,conj (d.vertex (v e)),by simpa using d.up e he,
        (d.bridge _ he).symm.map Complex.continuous_conj⟩
    · rintro e he f hf _ ⟨p,hp,rfl⟩ ⟨q,hq,eq⟩ up
      have u : q = p := Complex.conjCLE.injective eq
      subst q
      exact (d.side _ he _ hf _ hp hq).2 (by simpa using up)
    · rintro e he f hf lt _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ a b
      exact order e he f hf lt p hp q hq (by simpa using a) (by simpa using b)

variable [Fintype α] {R : ι → Tracks α} {E : Finset α}

theorem good (size : (Fintype.card α)^2 ≤ 2^h)
    (test : ∀ S ⊆ E, S.card ≤ 4 → ∀ U : Finset ι, k < U.card →
      ∃ i ∈ U, Nonempty (Drawing (R i) S v w)) : Cut.Good (data R size) v w E k := by
  intro T sub small U hu
  obtain ⟨i,hi,⟨d⟩⟩ := test T sub small U hu
  obtain ⟨z,m,a,b⟩ := d.success
  exact ⟨i,hi,z,realize size m,a,b⟩

end Tracks

end Voronoi.Log
