import Voronoi.Aspect.Transfer

/-!
# One direction for all comparisons at a contact
-/

namespace Voronoi.Aspect

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {z z' : S.label}
open Breadth
open Bundle (stretch expanded projection station_step measured translate perpendicular)
variable {m l₀' : ℕ}

structure Facing (S : Sample R3 χ) (N : R3) (θ c ε J D : ℝ)
    (i : Finset S.label) (x : S.label) (V : R3) : Prop where
  unit : ‖V‖ = 1
  tilt : ∀ j ∈ S.M, ∀ y ∈ j,
    dist (stretch N θ (S.Q j y)) (stretch N θ (S.Q i x)) ≤ 2*ε*D →
    Test J c θ D (S.r i) (S.r j) ‖normal S i x-normal S j y‖ →
    Tilt θ D (S.r i) (normal S i x) (normal S j y) V

theorem facing_at (p : Setup c ε η J) (e : AtMark S N θ c k) (cap : Common S c)
    (m : i ∈ S.M) (mem : k ∈ S.M) (h : z ∈ k)
    (band : Guard.band S k = Guard.band S i) (size : S.d k = D)
    (t : dist (stretch N θ (S.Q i x)) (stretch N θ (S.Q k z)) ≤ η*D)
    (a : θ*S.r i*‖normal S i x-normal S k z‖ ≤ η*D) :
    ∃ V, Facing S N θ c ε J D i x V := by
  obtain ⟨W,w⟩ := obstacle e p.tiny mem h
  have d := S.positive_d _ mem
  have pc := p.pos
  have pt := e.pt
  have positive : 0 < 1000000*c*θ*S.d k := by positivity
  refine ⟨_,Frame.dir_unit (positive.trans_le w.size.1),?_⟩
  intro j u y hy near test
  have pair : Comparison S N θ c k j z y := by
    refine ⟨e,pc,p.tiny,mem,u,h,hy,?_⟩
    rw [← size] at t near
    refine (dist_triangle _ (stretch N θ (S.Q i x)) _).trans ?_
    have q : 2*ε+η ≤ c*c := by linarith only [p.small,p.pe,p.eh,p.cube]
    linarith only [near,t,mul_le_mul_of_nonneg_right q d.le]
  rw [← size] at a test ⊢
  exact (pair.push w).transfer p pt (by linarith only [e.size,pt]) (S.positive_r _ m)
    (S.positive_r _ mem) (S.positive_r _ u) d (within_band m mem band.symm)
    (within_band mem m band) a (S.L z).unit (norm_normal mem h) (norm_normal u hy)
    (cap _ mem _ h _ u _ hy) test

theorem facing (p : Setup c ε η J) (e : Beam S N θ c) (cap : Common S c)
    (m : i ∈ S.M) (mx : x ∈ i) (l : Loan S N θ η D i k) :
    ∃ V, Facing S N θ c ε J D i x V := by
  obtain ⟨z,h,t,a⟩ := l.close _ mx
  exact facing_at p (e.atMark l.mem) cap m l.mem h l.band l.size t a

end
end Voronoi.Aspect
