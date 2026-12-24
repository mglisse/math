import Voronoi.Branches.Tree

/-!
# Packing records in an ancestral order
-/

namespace Voronoi.Depths

open Finset Branches
open scoped Classical
noncomputable section

variable {γ : Type} [PartialOrder γ]
variable {A R V U : Finset γ} {j : γ → ℤ} {F n k : ℕ} {a b c d v w : γ}
variable {G H L : ℤ} {f g : γ → γ}

/-- The levels record spatial scale, which decreases down the tree. -/
def Close (j : γ → ℤ) (G : ℤ) (a b : γ) : Prop :=
  ∃ c, c ≤ a ∧ c ≤ b ∧ j c < j a + G ∧ j c < j b + G

theorem Close.refl (j : γ → ℤ) (h : 0 < G) (a : γ) : Close j G a a :=
  ⟨a,le_rfl,le_rfl,by omega,by omega⟩

theorem Close.symm (p : Close j G a b) : Close j G b a := by
  obtain ⟨c,u,v,l,r⟩ := p
  exact ⟨c,v,u,r,l⟩

theorem Close.mono (p : Close j G a b) (h : G ≤ H) : Close j H a b := by
  obtain ⟨c,u,v,l,r⟩ := p
  exact ⟨c,u,v,by omega,by omega⟩

theorem Close.add (p : Close j G a b) (q : Close j H b d)
    (τ : Tree γ F) (z : StrictAnti j) : Close j (G + H) a d := by
  obtain ⟨c,u,v,l,r⟩ := p
  obtain ⟨w,m,n,x,y⟩ := q
  have := z.antitone v
  have := z.antitone m
  rcases τ.chain v m with t|t
  · exact ⟨c,u,t.trans n,by omega,by omega⟩
  · exact ⟨w,t.trans u,n,by omega,by omega⟩

def Apart (j : γ → ℤ) (G : ℤ) (R : Finset γ) :=
  ∀ a ∈ R, ∀ b ∈ R, Close j G a b → a = b

def packing (A : Finset γ) (j : γ → ℤ) (G : ℤ) :=
  (A.powerset.filter (Apart j G)).sup card

theorem packed (s : R ⊆ A) (d : Apart j G R) : R.card ≤ packing A j G :=
  le_sup (f:=card) (mem_filter.mpr ⟨mem_powerset.mpr s,d⟩)

theorem packing_le (A : Finset γ) (j : γ → ℤ) (G : ℤ) : packing A j G ≤ A.card :=
  Finset.sup_le fun _ h => card_le_card (mem_powerset.mp (mem_filter.mp h).1)

theorem maximum (A : Finset γ) (j : γ → ℤ) (G : ℤ) :
    ∃ R ⊆ A, Apart j G R ∧ packing A j G = R.card := by
  have h : (A.powerset.filter (Apart j G)).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Apart]⟩⟩
  obtain ⟨R,a,b⟩ := exists_max_image _ card h
  obtain ⟨s,d⟩ := mem_filter.mp a
  exact ⟨R,mem_powerset.mp s,d,le_antisymm (Finset.sup_le b) (le_sup (f:=card) a)⟩

theorem augment (h : 0 < G) (z : G ≤ H) (s : R ⊆ A) (l : Apart j H R)
    (mem : ∀ v ∈ V, f v ∈ A)
    (sep : ∀ v ∈ V, ∀ w ∈ V, Close j G (f v) (f w) → v = w)
    (far : ∀ v ∈ V, ∀ a ∈ R, ¬ Close j G (f v) a) :
    R.card + V.card ≤ packing A j G := by
  have inj : Set.InjOn f (↑V : Set γ) := by
    intro v m w n e
    exact sep v m w n (by rw [e]; exact Close.refl j h (f w))
  have dis : Disjoint R (V.image f) := by
    refine disjoint_left.mpr fun x a b => ?_
    obtain ⟨v,m,rfl⟩ := mem_image.mp b
    exact far v m _ a (Close.refl j h (f v))
  rw [← card_image_iff.mpr inj,← card_union_of_disjoint dis]
  refine packed (union_subset s (image_subset_iff.mpr mem)) ?_
  intro a u b t e
  rcases mem_union.mp u with m|m <;> rcases mem_union.mp t with p|p
  · exact l _ m _ p (e.mono z)
  · obtain ⟨v,x,rfl⟩ := mem_image.mp p
    exact (far _ x _ m e.symm).elim
  · obtain ⟨v,x,rfl⟩ := mem_image.mp m
    exact (far _ x _ p e).elim
  · obtain ⟨v,x,rfl⟩ := mem_image.mp m
    obtain ⟨w,y,rfl⟩ := mem_image.mp p
    exact congrArg f (sep v x w y e)

end
end Voronoi.Depths
