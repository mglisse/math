import Voronoi.ColumnChoices.Reference

/-!
# Obtaining the required data on one test
-/

namespace Voronoi.ColumnChoices

open Finset Log.Cut.Overlap OffsetWalks
open scoped Classical
noncomputable section

variable {β : Type} {E F W : Finset (β × β)} {e f k : β × β}
variable {n m h r : ℕ} {P : Fin n → (β × β) → (β × β) → Prop}
variable {T U : Finset (Fin n)}

open Exponent Exponent.Count Nearest Synchrony Exposure Sectors WalkSteps
variable {c ε η J s : ℝ} {d k l : ℕ} {S : Sample R3 (some d)}
variable {G : S.label → S.label → Prop} {w : Finset S.label → ℝ} {Y : Layout S}
variable {X : LocalSteps S c ε η J s w G n} {L : S.label → Site R3}
variable {E W F B : Finset (S.label × S.label)} {e f : S.label × S.label}
variable {r' b : Fin (S.k+2)} {o : Bool} {t : Fin m → Fin n}

theorem Fixed.measures (p : Fixed X L t E) (w : W ⊆ B) (s : B ⊆ E)
    (ref : ∀ e ∈ W, ∃ f ∈ B, f.2 = e.2 ∧ f.1 ≠ e.1 ∧ ∀ i, earlier X L (t i) f e) :
    LocalFrames.Measures S (views X t B) W L := by
  refine ⟨fun _ _ h => w h,?_,fun i e => p.forward i e.val (s e.property),
    fun x b h => p.lower (x,b) (s h),?_⟩
  · intro x b h
    obtain ⟨⟨a,y⟩,m,eq,ne,u⟩ := ref _ h
    change y = b at eq
    subst y
    refine ⟨a,m,ne,?_⟩
    intro i
    obtain ⟨g,r,v⟩ := u i
    have hg : g ∈ B := r.elim (fun e => e.symm ▸ m) (fun e => e.symm ▸ w h)
    exact ⟨⟨g,hg⟩,v⟩
  rcases p.division with a|⟨a,b⟩
  · exact .inl (fun x b h => a (x,b) (s h))
  exact .inr ⟨fun x b h => a (x,b) (s h),fun i e f => b i e.val (s e.property) f.val (s f.property)⟩

theorem sufficient (ready : LocalFrames.Ready Y c m) (roles : RoleGraph S G r' b)
    (sub : ∀ e ∈ E, G e.1 e.2)
    (p : Fixed X (directed Y.1 o) t E)
    (space : Spaced t (span h)) (s : F ⊆ E)
    (ref : ∀ e ∈ F, ∃ f ∈ E, f.2 = e.2 ∧ f.1 ≠ e.1 ∧ ∀ i, earlier X (directed Y.1 o) (t i) f e) :
    AngleRules.Sufficient (directed Y.1 o) F h := by
  intro e m W w size
  obtain ⟨B,near,cap,root,inc,ord⟩ := expand s m w size
    (fun f e => ∀ i, earlier X (directed Y.1 o) (t i) f e) ref
  exact nearby ready roles sub near cap root space
    (p.measures inc (near.trans (filter_subset _ _)) ord)

end
end Voronoi.ColumnChoices
