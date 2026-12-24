import Voronoi.Chords.Skip
import Voronoi.ContactOrder.Grid

/-!
# Grouping a graph by data of the lifted edges
-/

namespace Voronoi.Chords

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle Copies
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N T X Y U V W O : R3} {a b d m r s c θ τ ε δ σ h t A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}

variable {X₀ : Type} [MetricSpace X₀]
variable {z₀ : S.label → S.label → X₀}

def Common (name : S.label → S.label → β) (x y u v : S.label) :=
  name x y = name u v ∨ name y x = name v u

def Around (F : S.label → S.label → Prop) (name : S.label → S.label → β)
    (z₀ : S.label → S.label → X₀) (r : ℝ) :=
  ∀ ⦃x y u v⦄, F x y → F u v → Common (S:=S) name x y u v → dist (z₀ x y) (z₀ u v) ≤ r

def Together (F : S.label → S.label → Prop) (z₀ : S.label → S.label → X₀) (r : ℝ) :=
  ∀ ⦃x y u v⦄, F x y → F u v → dist (z₀ x y) (z₀ u v) ≤ r

theorem boxes (h : 0 < ε) (pack : Spatial.Packing X₀ (K+1) n)
    (near : Around (S:=S) F name z₀ (K*ε))
    (pay : ∀ G, (∀ ⦃x y⦄, G x y → F x y) → (∃ x y, G x y) →
      Together (S:=S) G z₀ ε → Price π₀ name G q) :
    Price π₀ name F (q*(2*(n*2))) := by
  intro E g
  let f := fun e : β × β => z₀ (π₀ e.1) (π₀ e.2)
  refine ContactOrder.boxes (f:=f) h pack ?_ ?_
  · intro a e m z l eq
    obtain ⟨d,r,t⟩ := g e m
    obtain ⟨i,u,v⟩ := g z l
    apply near d i
    cases a
    · exact .inl (r.trans (eq.trans u.symm))
    exact .inr (t.trans (eq.trans v.symm))
  intro H sub ne together
  let G := fun x y => ∃ e ∈ H, π₀ e.1 = x ∧ π₀ e.2 = y
  obtain ⟨e,m⟩ := ne
  refine pay G ?_ ⟨_,_,e,m,rfl,rfl⟩ ?_ H ?_
  · rintro x y ⟨z,l,rfl,rfl⟩
    exact (g _ (sub l)).1
  · rintro x y u v ⟨j,l,rfl,rfl⟩ ⟨k,d,rfl,rfl⟩
    exact together j l k d
  exact fun z l => ⟨⟨z,l,rfl,rfl⟩,(g _ (sub l)).2⟩

omit [Fintype β] in
theorem Common.symm (h : Common (S:=S) name x y u v) : Common (S:=S) name u v x y :=
  h.imp Eq.symm Eq.symm

omit [Fintype β] in
theorem Common.labels (left : ∀ x y, π₀ (name x y) = x)
    (h : Common (S:=S) name x y u v) : x = u ∨ y = v := by
  rcases h with l|l
  · exact .inl ((left _ _).symm.trans ((congrArg π₀ l).trans (left _ _)))
  exact .inr ((left _ _).symm.trans ((congrArg π₀ l).trans (left _ _)))

end
end Voronoi.Chords
