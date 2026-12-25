import Voronoi.LocalFrames.Trial
import Voronoi.Short.Resources

/-!
# Absolute capacities for local tests
-/

namespace Voronoi.LocalFrames

open Finset Exponent Exponent.Count Exponent.Nearest Angular AngularScale Exposure Sectors
open scoped Classical
noncomputable section

variable {d n q m b : ℕ} {S : Sample R3 (some d)}
variable {i j k x y z u v a : S.label} {r s : Fin (S.k+2)} {V : Finset S.label}
variable {Y : Layout S} {safe : Safety S} {F : S.label → S.label → Prop}
variable {L : S.label → Site R3} {p : Polar.Parameters R3 q}
variable {W : Finset (S.label × S.label)} {o : Bool}
open Ribbon (Edges Rows)
variable {row : Rows S F n} {g : Prepared Y p row b o}

theorem scales (d : Decomposition R3 q) : ∃ p : Polar.Parameters R3 q, Scale p.ε p.K := by
  obtain ⟨K,M,u,v,e,p,g⟩ := tune d.factor d.enough
  have pk := (g e p le_rfl).pk
  have pj : 0 < jump K := by unfold jump; positivity
  let ε := min e (η/(48*jump K))
  have pos : 0 < ε := lt_min p (by unfold η; positivity)
  have st := g ε pos (min_le_left _ _)
  have tiny := st.tiny.trans (by norm_num [η] : η ≤ 1/1000)
  have a : ε ≤ η/(48*jump K) := min_le_right _ _
  have small : 48*jump K*ε ≤ η := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp a
  exact ⟨⟨d,ε,tiny,K,M,u,v,st⟩,st.kbig,pos,st.tiny,small⟩

def Ready (Y : Layout S) (c : ℝ) (n : ℕ) :=
  ∀ ⦃F : S.label → S.label → Prop⦄ ⦃ε η J s₀ : ℝ⦄ ⦃w : Finset S.label → ℝ⦄
      (d₀ : Breadth.Steps S c ε η J s₀ w F n) ⦃V r s o W⦄,
    Facing.Directional d₀ V → (labels S F).card ≤ 186 → RoleGraph S F r s → Edges S F →
      Measures S d₀.row W (directed Y.1 o) → AngleRules.Supplied (directed Y.1 o) W

theorem ready :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c, 0 < c → c ≤ c₀ → ∀ d : ℕ, ∃ n : ℕ,
      ∀ S : Sample R3 (some d), ∃ Y : Layout S, Ready Y c (n+1) := by
  obtain ⟨decomp⟩ := RealAlgebra.Context.angular 20
  obtain ⟨p,sc⟩ := scales decomp
  refine ⟨p.δ/1000,div_pos p.pos (by norm_num),?_⟩
  intro c pc cap d
  obtain ⟨ε,η,J,a⟩ := Breadth.Setup.make pc (by linarith only [cap,p.small])
  obtain ⟨n,h⟩ := supply (d₁:=d) p a (by linarith only [cap,p.pos]) (need p d)
  refine ⟨n,?_⟩
  intro S
  obtain ⟨Y,sup,good⟩ := h S
  refine ⟨Y,?_⟩
  intro F ε η J s₀ w d₀ V r s o W v size roles e meas
  exact read sup good sc d₀ v size roles e meas

end
end Voronoi.LocalFrames
