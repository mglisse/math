import Voronoi.StationStars.Trials

/-!
# Testing one neighborhood at a time
-/

namespace Voronoi.StationStars

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps Stations Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {f : Frame R3} {s : ℝ} {w : Finset S.label → ℝ}
variable {T₈ : Table S Z 8} {R₀ : Fin 8 → Set ℝ}

/-- Only the edges within two changes of e are synchronized. -/
def Around (T : Table S Z 8) (V : Bool → Z → β) (E : Finset Z)
    (L : ℕ) (f : Frame R3) :=
  ∀ F ⊆ E, F.Nonempty → (∀ x ∈ F, ∀ y ∈ F, Walk V E x 4 y) →
    ∃ O s r, Stage (move T O) V F L f s r

theorem Around.single (p : Around T₈ V E L f) (m : e ∈ E) (u : z ∈ E)
    (eq : V false e = V false z) (v : Bad T₈ V E f e) (h : Bad T₈ V E f z) :
    (T₈.l e).2 = (T₈.l z).2 := by
  let F := E.filter fun y => Walk V E e 2 y
  have same (x) (mx : x ∈ F) (y) (my : y ∈ F) : Walk V E x 4 y :=
    (mem_filter.mp mx).2.flip.join (mem_filter.mp my).2
  have ne : e ∈ F := mem_filter.mpr ⟨m,(Walk.start (V:=V) m).long (by decide)⟩
  have r := (Walk.start m).next eq u
  have nz : z ∈ F := mem_filter.mpr ⟨u,r.long (by decide)⟩
  obtain ⟨O,s,b,p⟩ := p _ (filter_subset _ _) ⟨e,ne⟩ same
  obtain ⟨x,a,c,w⟩ := v
  obtain ⟨y,l,t,d⟩ := h
  have v₀ : Bad T₈ V F f e :=
    ⟨x,mem_filter.mpr ⟨a,((Walk.start m).next c a).long (by decide)⟩,c,w⟩
  have v₁ : Bad T₈ V F f z := ⟨y,mem_filter.mpr ⟨l,r.next t l⟩,t,d⟩
  exact p.single ne nz eq (v₀.move O) (v₁.move O)

theorem Around.paid (p : Around T₈ V E L f) (t : Seen T₈ V E L) :
    ThinAt V (E.filter (Bad T₈ V E f)) L := by
  let W := E.filter (Bad T₈ V E f)
  let A (j : β) := W.filter fun x => V false x = j
  refine Thin.of_charged ⟨A,fun _ => ∅,?_,by simp,
    fun _ m => Or.inl (mem_filter.mpr ⟨m,rfl⟩)⟩
  intro j
  have sub : A j ⊆ E := (filter_subset _ _).trans (filter_subset _ _)
  have st (e) (m : e ∈ A j) : V false e = j := (mem_filter.mp m).2
  refine t.copies.one false sub st ?_
  intro e m z u
  have w := (st _ m).trans (st _ u).symm
  exact Prod.ext (t.copies.fixed false (sub m) (sub u) w)
    (p.single (sub m) (sub u) w (mem_filter.mp (mem_filter.mp m).1).2
      (mem_filter.mp (mem_filter.mp u).1).2)

end
end Voronoi.StationStars
