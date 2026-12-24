import Voronoi.Incline.Cover

/-!
# Localizing a recurrent pair in direction space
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

def code (N : R3) (U : ℝ) (u : R3) : Space := (U • u, inner ℝ u N)

theorem code_neg (N : R3) (U : ℝ) (u : R3) : code N U (-u) = -code N U u := by
  simp [code]

theorem code_near (p : 0 < U) :
    dist (code N U u) (code N U v) ≤ D ↔ U * ‖u-v‖ ≤ D ∧ |inner ℝ (u-v) N| ≤ D := by
  rw [Prod.dist_eq,max_le_iff]
  change dist (U • u) (U • v) ≤ D ∧ dist (inner ℝ u N) (inner ℝ v N) ≤ D ↔ _
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos p,Real.dist_eq,inner_sub_left]

theorem endpoints (p : 0 < ε) (d : 0 < H) (pos : 0 < U)
    (lo : Step V L O N i j ε H x y) (hi : Step V L O N i j ε H U A)
    (small : A ≤ 1/10) (gap : y ≤ U/100) :
    dist (code N U (L i).u) (code N U (L j).u) ≤ 20*ε*H ∨
    dist (code N U (L i).u) (-(code N U (L j).u)) ≤ 20*ε*H := by
  obtain ⟨X,u,r,b,v,h⟩ := lo
  obtain ⟨Y,z,s,a,w,l⟩ := hi
  obtain ⟨f,n,e⟩ := frame v.unit (L i).unit v.perpendicular
  let k := (L j).face (L i).u
  have t := ((L j).face_same (L i).u)
  have x : |inner ℝ k.u f.N| ≤ ε*H := by rw [n,t.angle]; exact v.small (.inr rfl) p d
  have y : |inner ℝ k.u z| ≤ ε*H := by rw [t.angle]; exact w.small (.inr rfl) p d
  have m : ‖f.N-N‖ ≤ U/100 := by rw [n,v.angle]; exact h.2.trans gap
  have front : 0 ≤ inner ℝ k.u f.e := by rw [e]; exact (L j).face_pos (L i).u
  have perp : inner ℝ f.e z = 0 := by rw [e]; exact w.perpendicular
  have a₀ := spread w.unit perp front k.unit x y pos m
    (by rw [w.angle]; exact l.1) (by rw [w.angle]; exact l.2.trans small)
  have close : dist (code N U (L i).u) (code N U k.u) ≤ 20*ε*H := by
    rw [dist_comm,code_near pos,← e]
    exact ⟨by linarith only [a₀.1],by linarith only [a₀.2,mul_pos p d]⟩
  rcases t.2 with same|same
  · exact .inl (by rw [← same]; exact close)
  exact .inr (by rw [← code_neg,← same]; exact close)

end
end Voronoi.Incline
