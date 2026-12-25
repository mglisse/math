import Voronoi.PinnedRadii.High

/-!
# Choosing on just one edge between short arms and escaping arms
-/

namespace Voronoi.PinnedRadii

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Bundle Chords Copies
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N T X Y U V W O : R3} {a d m r s c θ τ ε δ σ h t A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}
variable {D L : ℝ}

variable {W₀ : Chords.Table S n}

def Legs (S : Sample R3 χ) (c : ℝ) (i : Finset S.label) (x : S.label) (a : ℝ) :=
  ∀ z ∈ i, x ≠ z → Partner S c i x z ∧ arm S x z ≤ a

def Arms (S : Sample R3 χ) (c : ℝ) (i j : Finset S.label) (x y : S.label) (a d : ℝ) :=
  ∃ H L, Chords.Long S c i j x y H L ∧ a ≤ H ∧ d ≤ L

theorem extract (g : RayGrid) (p : Reserved S F W₀ c δ B A K R)
    (b : Fin n → S.label → S.label → ℝ)
    (lim : b = lowCap S W₀ B ∨ b = highCap S B)
    (e : F x y) (m : Fintype.card (Option (Option (Fin g.n)))*q < n) :
    ∃ r : Fin (q+1) ↪o Fin n, (∀ t, Legs S c (W₀ (r t) x y) x (b (r t) x y)) ∨
      ∀ t s, Arms S c (W₀ (r t) x y) (W₀ (r s) x y) x y (b (r t) x y) (b (r s) x y) := by
  choose v u using fun t => g.cover p b lim t e
  obtain ⟨a,r,h⟩ := Count.repeated v m
  have f (t) : g.tag S c W₀ b a (r t) x y := (h t) ▸ u (r t)
  refine ⟨r,?_⟩
  cases a with
  | none => exact .inl f
  | some l =>
    right
    intro t s
    rcases l with _|l
    · obtain ⟨H,i,o,w,h⟩ := f t
      obtain ⟨L,j,k,_,d⟩ := f s
      exact ⟨H,L,(w _).long (p.mixed e _) (p.mixed e _) i o j k,h,d⟩
    obtain ⟨U,H,i,m,h,z⟩ := f t
    obtain ⟨V,L,j,o,d,k⟩ := f s
    exact ⟨H,L,Chords.Aligned.long ⟨p.mixed e _,p.mixed e _,p.cap p.capδ e e _ _,
      i,j,m _,o _,(g.close _ _ i.unit.le j.unit.le (z.trans k.symm)).le⟩,h,d⟩

end
end Voronoi.PinnedRadii
