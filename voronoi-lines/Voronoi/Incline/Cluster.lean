import Voronoi.Incline.Endpoints

/-!
# Choosing the frame and orientations on one cluster
-/

namespace Voronoi.Incline

open Finset Exponent Departure
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j k : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f g : Frame R3} {L S : ι → Site R3} {Z : ι → R3} {h : Site R3}
variable {n m q l : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {s t x y r w A H K B D U R M ε δ θ η ρ σ α β τ γ : ℝ}
variable {X Y O Q N T W p u v z : R3}
variable {C : Gauge} {k₀ : Fin n}

def oriented (L : ι → Site R3) (N : R3) (U D : ℝ) (z : Space) (i : ι) :=
  if dist z (code N U (L i).u) ≤ 2*D then L i else (L i).rev

theorem same (L : ι → Site R3) (N : R3) (U D : ℝ) (z : Space) (i : ι) :
    (L i).Same (oriented L N U D z i) := by
  rw [oriented]
  split
  · exact ⟨rfl,.inl rfl⟩
  exact same_rev _

theorem oriented_close {z : Space} (w : Within D (code N U (L i).u) z) :
    dist (code N U (oriented L N U D z i).u) z ≤ 2*D := by
  rw [dist_comm,oriented]
  split
  · assumption
  next v =>
    change dist z (code N U (-(L i).u)) ≤ _
    rw [code_neg]
    exact w.resolve_left v

theorem cluster (pos : 0 < H) (top : H ≤ U) (low : Step V L O N i j C.ε H x y)
    (gap : y ≤ U/100) :
    let P := fun i => code N U (L i).u
    let D := 20*C.ε*H
    let I := block V P D (P i)
    let S := oriented L N U D (P i)
    ∃ f : Frame R3, ‖f.N-N‖ ≤ y ∧ Bundle C I S f H U := by
  intro P D I S
  obtain ⟨X,u,r,θ,w,m⟩ := low
  obtain ⟨f,n,e⟩ := frame w.unit (L i).unit w.perpendicular
  have north : ‖f.N-N‖ ≤ y := by rw [n,w.angle]; exact m.2
  have near (a) (ha : a ∈ I) :
      U * ‖(S a).u-f.e‖ ≤ 40*C.ε*H ∧ |inner ℝ ((S a).u-f.e) N| ≤ 40*C.ε*H := by
    rw [e]
    have v := oriented_close (L:=L) (i:=a) (N:=N) (U:=U) (z:=P i) (D:=D) (mem_filter.mp ha).2
    have d := (code_near (pos.trans_le top)).mp v
    change U * ‖(S a).u-(L i).u‖ ≤ 2*(20*C.ε*H) ∧
      |inner ℝ ((S a).u-(L i).u) N| ≤ 2*(20*C.ε*H) at d
    constructor <;> linarith only [d.1,d.2]
  refine ⟨f,north,pos,top,fun _ ha => (near _ ha).1,?_⟩
  intro a ha
  have h := near a ha
  have v := abs_real_inner_le_norm ((S a).u-f.e) (f.N-N)
  rw [inner_sub_right,inner_sub_left (S a).u f.e f.N,f.eN,sub_zero] at v
  have d := abs_add_le (inner ℝ (S a).u f.N-inner ℝ ((S a).u-f.e) N)
    (inner ℝ ((S a).u-f.e) N)
  rw [sub_add_cancel] at d
  linarith only [d,h.1,h.2,v,mul_pos C.pos pos,
    mul_le_mul_of_nonneg_left (north.trans gap) (norm_nonneg ((S a).u-f.e))]

end
end Voronoi.Incline
