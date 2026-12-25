import Voronoi.SignWords.Induction

/-!
# Counting all flags cut out by functions with bounded changes
-/

namespace Voronoi.SignWords

open Finset ThomCuts
open scoped Classical
noncomputable section

variable {ι : Type} {W U J : Finset ι} {C : Finset ℝ} {a : ℝ} {H : ι → ℝ}
variable {i j : ι} {m b n : ℕ} {P : ι → Prop}

def options (W : Finset ι) (H : ι → ℝ) (m : ℕ) :=
  (words W H m).image fun J => W ∩ J

theorem cap (H : ι → ℝ) (u : W.card ≤ b) (m : ℕ) :
    (options W H m).card ≤ count b m := card_image_le.trans (size H u m)

theorem covered (H : ι → ℝ) (W : Finset ι) {Q : ℝ → Prop}
    (p : Changes m Q) (t : ∀ i ∈ W, P i ↔ Q (H i)) :
    W.filter P ∈ options W H m := by
  obtain ⟨C,c,d⟩ := p
  have z : Stable W H C (fun i => Q (H i)) := stable d (fun _ _ => Iff.rfl)
  obtain ⟨J,g,w⟩ := represent z (Subset.refl W) (fun _ _ e => by rw [e]; exact id) c
  refine mem_image.mpr ⟨J,g,?_⟩
  ext i
  rw [mem_inter,mem_filter]
  exact and_congr_right (fun u => (w _ u).trans (t _ u).symm)

theorem uniform (H : ι → ℝ) (W : Finset ι) (m : ℕ) :
    ∃ Z : Finset (Finset ι), Z.card ≤ ((W.card+1)*(W.card+1)*4)^m*2 ∧
      ∀ P : ℝ → Prop, Changes m P → W.filter (fun i => P (H i)) ∈ Z :=
  ⟨_,cap H le_rfl m,fun _ p => covered H W p (fun _ _ => Iff.rfl)⟩

end
end Voronoi.SignWords
