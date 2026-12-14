import Voronoi.Cubics.Expansion

/-!
# A compact box in coordinates adapted to the parabola
-/

namespace Voronoi.Cubics

open Exponent Exponent.Nearest Arbitrary Set Filter
open scoped Classical Topology RealInnerProductSpace
noncomputable section

variable {α β : Type} {m n : ℕ} {a b c d t u v w x y z r R ε : ℝ}

def ordinate (ε : ℝ) (p : R3) := 2*(p 1-1/2-(p 2)^2/4)/ε

def box (ε t R a b : ℝ) : Set R3 :=
  {p | p 0 ∈ Ioo (ε^2*t) (ε^2*(t+1)) ∧ ordinate ε p ∈ Ioo (-R) R ∧ p 2 ∈ Ioo a b}

def closedBox (ε t R a b : ℝ) : Set R3 :=
  {p | p 0 ∈ Icc (ε^2*t) (ε^2*(t+1)) ∧ ordinate ε p ∈ Icc (-R) R ∧ p 2 ∈ Icc a b}

theorem box_open : IsOpen (box ε t R a b) := by
  have coord (i : Fin 3) : Continuous (fun p : R3 => p i) := by fun_prop
  have h : Continuous (ordinate ε) := by unfold ordinate; fun_prop
  exact (isOpen_Ioo.preimage (coord 0)).inter
    ((isOpen_Ioo.preimage h).inter (isOpen_Ioo.preimage (coord 2)))

theorem box_subset : box ε t R a b ⊆ closedBox ε t R a b :=
  fun _ h => ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2.1,Ioo_subset_Icc_self h.2.2⟩

theorem read_height (h : 0 < ε) : ordinate ε (pt x (height ε z u) z) = u := by
  simp only [ordinate,pt_z,pt_y,height]
  field_simp
  ring

theorem put_height (p : R3) (h : 0 < ε) : height ε (p 2) (ordinate ε p) = p 1 := by
  unfold ordinate height
  field_simp
  ring

theorem closedBox_compact (h : 0 < ε) : IsCompact (closedBox ε t R a b) := by
  let f (s : ℝ × ℝ × ℝ) := pt s.1 (height ε s.2.2 s.2.1) s.2.2
  have cf : Continuous f := by
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      (show Continuous (fun s : ℝ × ℝ × ℝ => ![s.1,height ε s.2.2 s.2.1,s.2.2]) from
        continuous_pi fun i => by fin_cases i <;> simp [height] <;> fun_prop)
  have e : closedBox ε t R a b =
      f '' (Icc (ε^2*t) (ε^2*(t+1)) ×ˢ Icc (-R) R ×ˢ Icc a b) := by
    ext p
    constructor
    · intro g
      refine ⟨(p 0,ordinate ε p,p 2),⟨g.1,g.2⟩,?_⟩
      simp only [f,put_height _ h,pt_eta]
    · rintro ⟨⟨x,u,z⟩,g,rfl⟩
      exact ⟨g.1,(read_height h).symm ▸ g.2.1,g.2.2⟩
  rw [e]
  exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image cf

theorem point_in (h : 0 < ε) (hu : u ∈ Ioo (-R) R) (hz : z ∈ Ioo a b) :
    point ε (t+1/2) z u ∈ box ε t R a b := by
  have pos := sq_pos_of_pos h
  refine ⟨⟨mul_lt_mul_of_pos_left (by linarith : t < t+1/2) pos,
    mul_lt_mul_of_pos_left (by linarith : t+1/2 < t+1) pos⟩,?_,hz⟩
  rwa [point,read_height h]

end
end Voronoi.Cubics
