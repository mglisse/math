import Voronoi.Hulls.Motion

/-!
# Colors visible near a common spatial point
-/

namespace Voronoi.Hulls

open Finset Exponent Exponent.Count Nearest Budget Orders Short Anchors
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i j k : Finset S.label} {x y : S.label}
variable {ι β : Type} [Fintype ι] [LinearOrder ι]
variable {A : Finset R3} {f : Grid A} {w : R3 → ℕ} {g : ι → Finset S.label} {a : ι → ι}
variable {p : ι → R3} {t u : ι} {b D C K L n m : ℕ} {X Y Z : R3}

variable (v : Positions S w g a p)
variable {E : Finset (S.label × S.label)} {r : Fin b → E → ι}

variable {z : Finset S.label → Finset S.label → β}

/-- At most L colors can occur on a fixed pair when all contacts
are close to the same point on the scale of their own diameters. -/
def Local (S : Sample R3 χ) (z : Finset S.label → Finset S.label → β) (L : ℕ) :=
  ∀ (e : S.label × S.label) (Z : R3) (W : Finset β),
    (∀ c ∈ W, ∃ i ∈ S.M, ∃ T ⊆ i, e ∈ two T ∧ z i T = c ∧
      ∀ X ∈ feet S i, dist Z X ≤ 512*S.d i) → W.card ≤ L

def Projects (S : Sample R3 χ) (z : Finset S.label → Finset S.label → β) (K : ℕ) :=
  ∀ c, ∀ U : Finset (Finset S.label),
    (∀ T ∈ U, ∃ i ∈ S.M, T ⊆ i ∧ 2 ≤ T.card ∧ z i T = c) →
      U.card ≤ (support U).card * K

def Paid (K L : ℕ) (S : Sample R3 χ) :=
  ∃ (β : Type) (z : Finset S.label → Finset S.label → β), Local S z L ∧ Projects S z K

theorem Paid.restrict (h : Paid K L S) {M : Finset (Finset S.label)} (s : M ⊆ S.M) :
    Paid K L (S.within M s) := by
  obtain ⟨β,z,u,v⟩ := h
  refine ⟨β,z,?_,?_⟩
  · intro e Z W b
    apply u e Z
    intro c m
    obtain ⟨i,l,p⟩ := b c m
    exact ⟨i,s l,p⟩
  intro c U b
  apply v c
  intro T m
  obtain ⟨i,l,p⟩ := b T m
  exact ⟨i,s l,p⟩

namespace Positions
include v
omit [Fintype ι]

theorem overlap (tiles : Tiles f S.M (feet S) S.d) (rank : Ranks f 0 w)
    (h : Local S z L) : Spans.Overlap g a (fun i => z (g i)) L := by
  intro e t W r
  apply h e (p t)
  intro c m
  obtain ⟨i,T,⟨s,_,d⟩,q,l,b⟩ := r c m
  exact ⟨g i,v.mem i,T,s,q,d,fun _ y => v.near tiles rank l b y⟩

theorem inside (h : Projects S z K) : Spans.Inside g (fun i => z (g i)) K := by
  intro c U b
  apply h c
  intro T m
  obtain ⟨i,s,r,l⟩ := b T m
  exact ⟨g i,v.mem i,s,r,l⟩

end Positions

end
end Voronoi.Hulls
