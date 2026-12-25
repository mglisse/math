import Voronoi.SignWords.Starts

/-!
# Inserting an interval and the cut point in front of a word
-/

namespace Voronoi.SignWords

open Finset ThomCuts
open scoped Classical
noncomputable section

variable {ι : Type} {W U J : Finset ι} {C : Finset ℝ} {a : ℝ} {H : ι → ℝ}
variable {i j : ι} {m b n : ℕ} {P : ι → Prop}

def join (L B : Finset ι) (c d : Bool) (R : Finset ι) :=
  (if c then L else ∅) ∪ (if d then B \ L else ∅) ∪ (R \ B)

variable {c d : Bool} {R : Finset ι}

theorem left (u : i ∈ W) (p : H i < a) :
    i ∈ join (below W H a) (upto W H a) c d R ↔ c = true := by
  cases c <;> cases d <;> simp [join,below,upto,u,p,p.le]

theorem middle (u : i ∈ W) (p : H i = a) :
    i ∈ join (below W H a) (upto W H a) c d R ↔ d = true := by
  cases c <;> cases d <;> simp [join,below,upto,u,p]

theorem right (p : a < H i) :
    i ∈ join (below W H a) (upto W H a) c d R ↔ i ∈ R := by
  cases c <;> cases d <;> simp [join,below,upto,p.not_gt,p.not_ge]

def extend (W : Finset ι) (H : ι → ℝ) (Z : Finset (Finset ι)) :=
  ((starts W H ×ˢ starts W H) ×ˢ (univ : Finset (Bool × Bool)) ×ˢ Z).image
    fun t => join t.1.1 t.1.2 t.2.1.1 t.2.1.2 t.2.2

theorem included {Z : Finset (Finset ι)} (m : R ∈ Z) :
    join (below W H a) (upto W H a) c d R ∈ extend W H Z :=
  mem_image.mpr ⟨((_,_),(c,d),R),
    mem_product.mpr ⟨mem_product.mpr ⟨below_mem W H a,upto_mem W H a⟩,
      mem_product.mpr ⟨mem_univ _,m⟩⟩,rfl⟩

end
end Voronoi.SignWords
