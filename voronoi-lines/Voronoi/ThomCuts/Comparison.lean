import Voronoi.ThomCuts.Limit

/-!
# Uniform bounds on the changes of each comparison
-/

namespace Voronoi.ThomCuts

open Finset RealAlgebra RealAlgebra.Context Polynomial
open scoped Classical
noncomputable section

variable {A B W R : Type*} [CommRing R] {D : Context B W R}
variable {t x y : B → W → ℝ} {S : Set ℝ} {u z : ℝ} {m n : ℕ}

def Changes (m : ℕ) (P : ℝ → Prop) :=
  ∃ C : Finset ℝ, C.card ≤ m ∧ ConstantOff P C

theorem compare_all (U : Finset (Ring2 A)) :
    ∃ m : ℕ, ∀ (a a' : A) (J J' : Set (Index U)),
      Changes m (fun t => boundary U a J t ≤ boundary U a' J' t) := by
  let L := A × Set (Index U)
  let f (z : L × L) (t : ℝ) :=
    boundary U z.1.1 z.1.2 t ≤ boundary U z.2.1 z.2.2 t
  have p : (line (L × L)).formula f :=
    comparison (B:=L × L) U (fun z => z.1.1) (fun z => z.1.2) (fun z => z.2.1) (fun z => z.2.2)
      (scalar_line _)
  obtain ⟨m,c⟩ := RealAlgebra.Context.cuts p
  exact ⟨m,fun a a' J J' => c ((a,J),(a',J'))⟩

theorem Changes.not {P : ℝ → Prop} (d : Changes m P) :
    Changes m (fun t => ¬ P t) := by
  obtain ⟨C,c,h⟩ := d
  exact ⟨C,c,fun _ _ g _ a _ b l p => l (h g _ b _ a p)⟩

theorem Changes.congr {P Q : ℝ → Prop} (d : Changes m P) (u : ∀ t, P t ↔ Q t) :
    Changes m Q := (show P = Q from funext fun _ => propext (u _)) ▸ d

end
end Voronoi.ThomCuts
