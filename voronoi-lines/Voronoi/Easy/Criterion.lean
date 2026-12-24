import Voronoi.Links
import Voronoi.Breadth.Far

/-!
# Criteria for paying for an easy face
-/

namespace Voronoi.Easy

open Finset Exponent Exponent.Count Nearest Arbitrary Shadow Germ Bisectors Links
open scoped Classical
noncomputable section

variable {α : Type} {L : α → Site R3} {S T W : Finset α} {i j k l : α}
variable {Y : R3} {d h : ℝ} {a b x y : Site R3}
variable [LinearOrder α] [Fintype α] {M F G : Finset (Finset α)}
variable {X : Finset α → R3} {c : α → Fin 4} {e : α × α}
variable {n m r s p D : ℕ} {f : ℕ → ℕ}

omit [LinearOrder α] [Fintype α]
section

def chord (L : α → Site R3) (Y : R3) (i j : α) := dist ((L i).foot Y) ((L j).foot Y)

def Simple (L : α → Site R3) (T : Finset α) (Y : R3) :=
  ∃ d : ℝ, (∀ i ∈ T, ∀ j ∈ T, chord L Y i j ≤ d) ∧
   ((∀ i ∈ T, ∀ j ∈ T, i ≠ j → d ≤ 10*chord L Y i j) ∨
    Breadth.BroadAt L (1/10) T Y d)

def Few (L : α → Site R3) (T : Finset α) (Y : R3) (i j : α) :=
  ∀ x ∈ T, ∀ y ∈ T, x ≠ y → chord L Y i j ≤ chord L Y x y

theorem symmetry (L : α → Site R3) (Y : R3) (x y : α) :
    chord L Y x y = chord L Y y x := dist_comm ..

theorem station (a k : Site R3) (Y : R3) :
    dist (a.foot Y) (k.foot Y) ≤ ‖k.residual (a.foot Y)‖ + |k.station (a.residual Y)| := by
  have e : a.foot Y - k.foot Y =
      k.residual (a.foot Y) - k.station (a.residual Y) • k.u := by
    simp only [Site.residual,Site.foot,Site.atStation,Site.station,inner_sub_right,sub_smul]
    abel
  rw [dist_eq_norm,e]
  exact (norm_sub_le _ _).trans_eq (by rw [norm_smul,Real.norm_eq_abs,k.unit,mul_one])

theorem near (u : i ∈ T) (v : k ∈ T) (p : Few L T Y i j)
    (l : ∀ a ∈ T, chord L Y i a ≤ 5*max (chord L Y i j) ‖(L k).residual ((L i).foot Y)‖) :
    Simple L T Y := by
  let h := ‖(L k).residual ((L i).foot Y)‖
  refine ⟨10*max (chord L Y i j) h,?_,?_⟩
  · intro a ha b hb
    have e : chord L Y a b ≤ chord L Y i a + chord L Y i b :=
      dist_triangle_left _ _ _
    unfold h
    linarith only [e,l a ha,l b hb]
  rcases le_total h (chord L Y i j) with z|z
  · rw [max_eq_left z]
    exact .inl fun a ma b mb ne => mul_le_mul_of_nonneg_left (p _ ma _ mb ne) (by norm_num)
  rw [max_eq_right z]
  exact .inr ⟨k,v,i,u,by change (1:ℝ)/10*(10*h) ≤ h; linarith⟩

end

end
end Voronoi.Easy
