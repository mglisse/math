import Voronoi.Visits.Change

/-!
# When the width of every pair controls the width of a mark
-/

namespace Voronoi.Visits

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {α : Type} {S : Sample R3} {i j T U : Finset S.label} {x y : S.label}
variable {e : S.label × S.label} {k n b D m : ℕ} {u v : ℕ → ℕ}
variable {X Y Z : R3} {d h r c σ K A B H : ℝ} {a : ℤ}

def Comparable (K : ℝ) (S : Sample R3) :=
  ∀ i ∈ S.M, ∀ e ∈ two i,
    let h := pair (S.L e.1) (S.L e.2) (S.X i)
    width S i i ≤ K*h ∧ 1024*Bundle.gap (S.L e.1).u (S.L e.2).u*S.d i ≤ h

theorem within (i : Finset S.label) (s : T ⊆ i) (m : e ∈ two T) :
    pair (S.L e.1) (S.L e.2) (S.X i) ≤ width S i T ∧ width S i T ≤ width S i i := by
  obtain ⟨x,y,_⟩ := mem_two.mp m
  obtain ⟨a,l,b,r,p⟩ := (measured i ⟨_,x⟩).1
  exact ⟨max_le (upper _ x y) (upper _ y x),p.trans (upper _ (s l) (s r))⟩

theorem one_range (p : 1 ≤ K) (h : Comparable K S) : Ranges (4*K) 1 S := by
  intro e Z
  let A := S.L e.1
  let B := S.L e.2
  refine ⟨{pair A B Z/2},by simp,?_⟩
  intro i mi T sub m n near
  obtain ⟨x,y,d⟩ := mem_two.mp m
  obtain ⟨lo,hi⟩ := h i mi e (mem_two.mpr ⟨sub x,sub y,d⟩)
  obtain ⟨a,b⟩ := within i sub m
  have large := positive mi sub (show 2 ≤ T.card by omega)
  have pk : 0 < K := zero_lt_one.trans_le p
  have ph : 0 < pair A B (S.X i) := pos_of_mul_pos_right
    (large.trans_le (b.trans lo)) pk.le
  obtain ⟨r,l⟩ := compare (A₁:=A) (A₂:=B) (X:=S.X i)
    (near _ (Anchors.mem_feet (sub x))) (near _ (Anchors.mem_feet (sub y)))
    (by unfold A B; linarith only [hi])
  have z : 0 < pair A B Z := by linarith only [ph,r]
  refine ⟨_,mem_singleton_self _,half_pos z,?_,?_⟩
  · exact (show pair A B Z/2 ≤ pair A B (S.X i) by linarith only [l]).trans a
  exact (b.trans lo).trans ((mul_le_mul_of_nonneg_left r pk.le).trans_eq (by ring))

theorem comparable (p : 1 ≤ K) : Guard.Bound (χ:=none) (Comparable K) := by
  obtain ⟨f,s,r⟩ := bound (4*K) 1
  exact ⟨f,s,fun S h => r S (one_range p h)⟩

end
end Voronoi.Visits
