import Voronoi.Early.Visits

/-!
# Reading the marks on the selected edges
-/

namespace Voronoi.Early

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Copies SpatialTree TwoScales
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i : Finset S.label} {x y u v z : S.label}
variable {O : R3} {L R a b : ℝ} {D n q k m h B : ℕ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {P Q : Node f} {w : Node f → ℕ}
variable {F G : S.label → S.label → Prop} {V : Motion χ}
variable {U : Finset S.label → ℝ} {l : Finset S.label → S.label → S.label → ℝ}
variable {good : Finset S.label → S.label → S.label → Prop}

variable {r : Rows S f U l good F n} {s : Rows S f U l good G m}

def marks (r : Rows S f U l good F n) : Chords.Table S n :=
  fun t x y => if e : F x y then (r t ⟨(x,y),e⟩).mark else ∅

theorem read (r : Rows S f U l good F n) (t : Fin n) (e : F x y) :
    marks r t x y = (r t ⟨(x,y),e⟩).mark := dif_pos e

theorem listed (r : Rows S f U l good F n) :
    ∀ ⦃x y⦄, F x y → ∀ t, good (marks r t x y) x y := by
  intro x y g t
  rw [read r t g]
  exact (r t ⟨(x,y),g⟩).law

theorem record {d : Annuli n (ratio 32 R)} (pr : 1 ≤ R)
    (data : ∀ t e, Seen S O (d.lo t) (d.hi t) 32
      (l (r t e).mark e.val.1 e.val.2) (r t e).mark e.val.1 e.val.2) :
    Table S O F l (marks r) 32 R d := by
  refine ⟨by norm_num,pr,?_⟩
  intro x y g t
  rw [read r t g]
  exact data t ⟨(x,y),g⟩

def Test (S : Sample R3 χ) (U : Finset S.label → ℝ)
    (l : Finset S.label → S.label → S.label → ℝ)
    (good : Finset S.label → S.label → S.label → Prop)
    (R : ℝ) (q B : ℕ) :=
  ∀ {F : S.label → S.label → Prop} {O : R3} {W : Chords.Table S q}
    {d : Annuli q (ratio 32 R)}, Powers.Rings S U l O F W R d →
      (∀ ⦃x y⦄, F x y → ∀ t, good (W t x y) x y) →
        Price id (fun x _ => x) F B

end
end Voronoi.Early
