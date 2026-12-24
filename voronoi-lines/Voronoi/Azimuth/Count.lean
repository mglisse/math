import Voronoi.Azimuth.Scale

/-!
# Counting at a common angular threshold
-/

namespace Voronoi.Azimuth

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}

open Travel Paths
variable {H₀ ℓ α β γ : ℝ} {w₀ w₁ : Finset S.label → ℝ}
variable {Q₀ : Finset S.label → R3}
variable {F₀ : Finset (Finset S.label)}

variable {p : Axial.Parameters} {C₀ : Axial.Mesh p}
variable {g : Finset S.label → Finset S.label}
variable {N₁ : Finset S.label → R3}
variable {G : S.label → S.label → Prop}
variable {sign : Finset S.label → S.label → Bool}
variable {R₀ : R3}

theorem narrow (V : Motion) (P : Angles) (A₀ : Test p)
    (e : Descent.Params c ε η J K H)
    (pk : 10000000000000000 ≤ K) (tiny : 4*c ≤ p.ε) (pos : 0 ≤ M) :
    Guard.Bound (χ:=none) (fun S => ∃ D, Fits A₀ S D M η) := by
  obtain ⟨f,s,d⟩ := order V A₀ e pk tiny pos
  refine (stable A₀ M η).reduce V P e.toSetup ⟨f,s,?_⟩
  rintro S ⟨⟨D,v⟩,a,t,U,g,u⟩
  exact d S ⟨D,U,a,t,v.window g u,v.check⟩

theorem fits (A₀ : Test p) (pm : 1 ≤ M) :
    Guard.Bound (χ:=none) (fun S => ∃ D, Fits A₀ S D M M) := by
  obtain ⟨V⟩ := LinearSlice.motion
  obtain ⟨P⟩ := AngularScale.angles
  let K := max 10000000000000000 (4/p.ε)
  have pk : 10000000000000000 ≤ K := le_max_left ..
  obtain ⟨c,ε,η,J,H,e⟩ := Descent.params (show 1 ≤ K by linarith only [pk])
  have tiny : 4*c ≤ p.ε := by
    have l := (div_le_iff₀ p.pos).mp (show 4/p.ε ≤ K from le_max_right ..)
    linarith only [mul_le_mul_of_nonneg_right l e.pos.le,
      mul_le_mul_of_nonneg_left e.smallK p.pos.le]
  have mp := zero_lt_one.trans_le pm
  have large : 1 ≤ M/η := by
    rw [le_div_iff₀ e.ph,one_mul]
    exact e.hc.trans pm
  refine (narrow V P A₀ e pk tiny mp.le).split (Rising.count V P large) ?_
  rintro S ⟨D,u⟩
  let z := fun i => decide (S.d i ≤ η*(S.r i*D))
  refine ⟨z,?_⟩
  intro i _
  have sub : (S.piece z i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  by_cases a : z i = true
  · exact .inl ⟨D,u.pos,fun _ m => of_decide_eq_true ((mem_fiber.mp m).2.trans a),
      fun _ m => u.time _ (sub m),A₀.sub sub u.check⟩
  right
  intro j l k r g _ _ _ _ _
  have high : η*(S.r k*D) ≤ S.d k := le_of_not_ge
    (fun h => a ((mem_fiber.mp r).2.symm.trans (decide_eq_true h)))
  have rise : S.r j ≤ S.r k :=
    (le_mul_of_one_le_left (S.positive_r _ (sub l)).le large).trans g
  refine (u.short _ (sub l)).trans ?_
  change M*(S.r j*D) ≤ M/η*S.d k
  rw [div_mul_eq_mul_div,le_div_iff₀ e.ph]
  linarith only [mul_le_mul_of_nonneg_left high mp.le,
    mul_le_mul_of_nonneg_left rise (mul_pos (mul_pos mp u.pos) e.ph).le]

def Rule (P₀ : Sample R3 → ℝ → Prop) (K : ℝ) (S : Sample R3) :=
  ∃ A : ℝ, 0 < A ∧ (∀ i ∈ S.M, S.d i ≤ K*(S.r i*A)) ∧
    (∀ i ∈ S.M, ∀ x ∈ i, ∀ y ∈ i, S.r i*A*Flight.width S i y x ≤ K*S.d i^2) ∧
    P₀ S (K*A)

theorem Test.bound (A₀ : Test p) (pk : 1 ≤ K) :
    Guard.Bound (χ:=none) (Rule A₀.property K) := by
  have kp := zero_lt_one.trans_le pk
  let M := K*(100000000*K)
  have pm : 1 ≤ M := by
    unfold M
    nlinarith only [pk]
  obtain ⟨f,s,w⟩ := fits A₀ pm
  refine ⟨f,s,?_⟩
  rintro S ⟨A,b,d,z,g⟩
  let D := A/(100000000*K)
  have e : M*D = K*A := by unfold D M; field_simp
  refine w S ⟨D,by unfold D; positivity,?_,?_,by rw [e]; exact g⟩
  · intro i mi
    rw [mul_left_comm,e,mul_left_comm]
    exact d _ mi
  intro i m x h y k
  apply le_of_mul_le_mul_left _ kp
  refine le_trans ?_ (z _ m _ h _ k)
  exact le_of_eq (by unfold D; field_simp)

def Law (K ν : ℝ) := Rule (fun S B => Check S B ν) K

theorem bound (p : Axial.Parameters) (pk : 1 ≤ K) :
    Guard.Bound (χ:=none) (Law K (p.ε/16)) := by
  obtain ⟨C₀⟩ := Axial.mesh_exists p
  exact (moving C₀).bound pk

end
end Voronoi.Azimuth
