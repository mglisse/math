import Voronoi.RowPlanes.Centers

/-!
# When the intervals overlap, one test reads both scales
-/

namespace Voronoi.RowPlanes

open Finset SpatialTree Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Copies TwoScales Early RowScales
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i : Finset S.label} {x y u v z : S.label}
variable {O : R3} {L R a b : ℝ} {D n q k m h B : ℕ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {P Q : Node f} {w : Node f → ℕ}
variable {F G : S.label → S.label → Prop} {V : Motion χ}
variable {U : Finset S.label → ℝ} {l : Finset S.label → S.label → S.label → ℝ}
variable {good : Finset S.label → S.label → S.label → Prop}

variable {r : Rows S f U l good F n} {s : Rows S f U l good G m}

variable {p : Early.Visit S f U l good x y}

theorem rings (pr : 1 ≤ R) (test : Early.Test S U l good R q B)
    {d : Annuli q (ratio 32 R)} {k : Fin q → Fin n}
    (b : ∀ i e, size O (cells r (k i) e) ∈ Set.Icc (d.lo i) (d.hi i)) :
    Price id (fun x _ => x) F B := by
  let a₀ : Rows S f U l good F q := fun j => r (k j)
  refine test (O:=O) (d:=d) ?_ (listed a₀)
  refine ⟨record pr ?_,?_⟩
  · intro j e
    exact ring _ (b j (e,false))
  intro x y g j
  rw [read a₀ j g]
  let e : Edge F := ⟨(x,y),g⟩
  have top : (r (k j) e).top.radius ≤ d.hi j := (max_le_iff.mp (b j (e,true)).2).2
  exact (r (k j) e).bound.trans (mul_le_mul_of_nonneg_left top (by norm_num))

theorem shared [Nonempty (Edge F)] (o : Branches.Traversal w) (u : Ordered w r) (pr : 1 ≤ R)
    (pack : Spatial.Packing (R3 × ℝ) (64*ratio 32 R+2) D)
    (sz : width D m q ≤ n)
    (test : Early.Test S U l good R q B)
    {p : ℝ → R3} (g : Isometry p) (a : Fin n → ℝ)
    (h : ∀ i, Close (cells r i) (p (a i))) :
    (∃ t : Fin m → Fin n, Separated (a ∘ t) (fun j => scale (cells r (t j)))) ∨
    Price id (fun x _ => x) F B := by
  have k : 256 ≤ ratio 32 R := by unfold TwoScales.ratio; linarith only [pr]
  have v : Strips.Ordered w (cells r) := ordered o u
  obtain b|⟨O,d,t,b⟩ := split o v k pack sz g a h
  · exact .inl b
  exact .inr (rings pr test (d:=d) b)

end
end Voronoi.RowPlanes
