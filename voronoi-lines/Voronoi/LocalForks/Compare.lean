import Voronoi.LocalForks.Reserve

/-!
# Two consistent comparisons suffice on each four-edge path
-/

namespace Voronoi.LocalForks

open Finset Endpoint Timeline AngularCount Medians Reach Departure
open scoped Classical
noncomputable section

variable {α γ : Type} {E V : Finset (γ × γ)} {L : γ → α} {M k n m : ℕ}
variable {s : Bool} {A B C D : γ × γ} {X : Fin n → α → ℝ}
variable {R : Fin n → γ × γ → γ × γ → Prop}

def Compared (V : Finset (γ × γ)) (L : γ → α) (s : Bool)
    (R : Fin n → γ × γ → γ × γ → Prop) (X : Fin n → α → ℝ) :=
  ∀ A ∈ V, ∀ C ∈ V, side (!s) A = side (!s) C →
    Usually 1 (fun i => R i A C → X i (L (side s A)) ≤ X i (L (side s C)))

def Check (V : Finset (γ × γ)) (L : γ → α) (s : Bool)
    (R : Fin n → γ × γ → γ × γ → Prop) (k : ℕ) :=
  ∃ X : Fin n → α → ℝ, AffineOrder X ∧ Compared V L s R X ∧
    ∀ t : Fin k ↪o Fin n, ∀ ⦃A B C D⦄, Fork V L s (X ∘ t) A B C D → False

def width (k : ℕ) := 2*k+1+2

theorem single [Fintype γ] (a : Multiplicity E L M)
    (test : ∀ F ⊆ E, Patch F → Check F L s R k)
    (t : Fin (width k) ↪o Fin n) (y : V ⊆ E)
    (r : ∀ C ∈ V, Keeps E L s R t C) : Cheap V M := by
  apply a.single y s
  intro C h D g d
  by_contra v
  obtain ⟨A,u,i,j,z⟩ := r C h
  obtain ⟨B,w,o,p,x⟩ := r D g
  let F := ({A,B,C,D} : Finset (γ × γ))
  have sub : F ⊆ E := insert_subset u (insert_subset w (insert_subset (y h)
    (singleton_subset_iff.mpr (y g))))
  have m : Patch F := .four ⟨_,i⟩ ⟨_,o⟩ ⟨_,d⟩
  obtain ⟨X,l,b,stop⟩ := test F sub m
  have ha : A ∈ F := by simp [F]
  have hb : B ∈ F := by simp [F]
  have hc : C ∈ F := by simp [F]
  have hd : D ∈ F := by simp [F]
  have q := (b _ ha _ hc i).and (b _ hb _ hd o)
  obtain ⟨e,good⟩ := Exposure.suborder (m:=2*k+1) (q.sub t.injective) le_rfl
  let f := e.trans t
  have r₁ : Reserve F L s (X ∘ f) C := ⟨A,ha,i,j,fun a => (good a).1 (z (e a))⟩
  have r₂ : Reserve F L s (X ∘ f) D := ⟨B,hb,o,p,fun a => (good a).2 (x (e a))⟩
  rcases halves (l.restrict f) le_rfl (L (side (!s) C)) (L (side (!s) D)) with ⟨b,e⟩|⟨b,e⟩
  · obtain ⟨_,_,a⟩ := Medians.fork hc hd r₁ r₂ d v (half le_rfl b) e
    exact stop ((half le_rfl b).trans f) a
  obtain ⟨_,_,a⟩ := Medians.fork hd hc r₂ r₁ d.symm (Ne.symm v) (half le_rfl b) e
  exact stop ((half le_rfl b).trans f) a

end
end Voronoi.LocalForks
