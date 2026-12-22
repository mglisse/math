import Voronoi.Ribbon.Test

/-!
# A spatial group on one scale of transverse separation
-/

namespace Voronoi.Ribbon

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V : R3} {a M d m r s c θ τ ε δ σ h A B C D E H K M R ρ κ : ℝ}
variable {n q l₀ n₀ k₀ M₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {z : Finset S.label → R3} {g : Finset S.label → Finset S.label}
variable {f : ℕ → ℕ} {w : Finset S.label → ℝ}

structure Body (P : Angles χ) (S : Sample R3 χ) (N Z : R3) (c ε M θ h : ℝ) : Prop where
  tune : Setup P c ε M
  e : ‖N‖ = 1
  pt : 0 < θ
  ph : 0 < h
  slope : 2*θ ≤ c
  length : ∀ i ∈ S.M, 4000*S.d i < S.r i
  dir : ∀ i ∈ S.M, ∀ x ∈ i, ‖(S.L x).u-N‖ ≤ θ/2
  narrow : ∀ i ∈ S.M, 1000000*θ*S.d i ≤ c*h
  side : ∀ i ∈ S.M, 100*M*θ*S.d i ≤ h
  fit : ∀ i ∈ S.M, 1000000*h ≤ (P.atQ 0).δ*S.d i
  box : ∀ i ∈ S.M, ∀ x ∈ i, 4*θ*dist (stretch N θ (S.Q i x)) (stretch N θ Z) ≤ h
  chord : ∀ i ∈ S.M, ∃ x y, S.Hit i x y ∧
    4*c*h ≤ θ*dist (stretch N θ (S.Q i x)) (stretch N θ (S.Q i y))

namespace Body
variable (p : Body P S N Z c ε M θ h)
include p

theorem sub (a : I ⊆ S.M) : Body P (S.within I a) N Z c ε M θ h :=
  ⟨p.tune,p.e,p.pt,p.ph,p.slope,fun _ m => p.length _ (a m),fun _ m => p.dir _ (a m),
    fun _ m => p.narrow _ (a m),fun _ m => p.side _ (a m),fun _ m => p.fit _ (a m),
    fun _ m => p.box _ (a m),by
      intro i m
      obtain ⟨x,y,l,v⟩ := p.chord _ (a m)
      exact ⟨x,y,⟨m,l.left,l.right,l.ne⟩,v⟩⟩

theorem shift (O : R3) : Body P (S.inUnits O one_pos) N (Z-O) c ε M θ h := by
  refine ⟨p.tune,p.e,p.pt,p.ph,p.slope,?_,p.dir,?_,?_,?_,?_,?_⟩
  · intro j m
    change 4000*(S.d j/1) < S.r j/1
    rw [div_one,div_one]
    exact p.length _ m
  · intro j m
    change 1000000*θ*(S.d j/1) ≤ _
    rw [div_one]
    exact p.narrow _ m
  · intro j m
    change 100*M*θ*(S.d j/1) ≤ h
    rw [div_one]
    exact p.side _ m
  · intro j m
    change 1000000*h ≤ (P.atQ 0).δ*(S.d j/1)
    rw [div_one]
    exact p.fit _ m
  · intro j m x hx
    rw [translated_foot,translate p.pt]
    exact p.box _ m _ hx
  intro j m
  obtain ⟨x,y,e,t⟩ := p.chord _ m
  refine ⟨x,y,⟨m,e.left,e.right,e.ne⟩,?_⟩
  rw [measure_shift p.pt]
  exact t

theorem close (m : i ∈ S.M) (l : x ∈ i) : ‖(S.L x).u-N‖ ≤ θ := by
  linarith only [p.dir _ m _ l,p.pt]

theorem arc (a : S.Hit i x y) : ‖(S.L y).u-(S.L x).u‖ ≤ θ := by
  linarith only [p.dir _ a.mem _ a.left,p.dir _ a.mem _ a.right,
    norm_sub_le_norm_sub_add_norm_sub (S.L y).u N (S.L x).u,norm_sub_rev (S.L x).u N]

theorem slim (m : i ∈ S.M) : 100*h ≤ S.d i := by
  linarith only [p.fit _ m,mul_le_mul_of_nonneg_right (P.atQ 0).small (S.positive_d _ m).le,p.ph]

theorem bound (m : i ∈ S.M) (l : x ∈ i)
    (base : 4*θ*dist (stretch N θ 0) (stretch N θ Z) ≤ h) :
    ‖(S.L x).p‖ ≤ h := by
  have t := near_offset p.pt p.e (S.L x) (p.close m l) (S.X i)
    (dist_triangle_right (stretch N θ (S.Q i x)) (stretch N θ 0) (stretch N θ Z))
  linarith only [t,p.box _ m _ l,base]

theorem patch (base : 4*θ*dist (stretch N θ 0) (stretch N θ Z) ≤ h) :
    Patch S c M θ h := ⟨p.tune.pc,p.tune.cap,p.ph,p.slope,p.tune.big,p.side,
  fun _ m => p.slim m,fun _ m _ l => p.bound m l base,fun _ _ _ a => p.arc a⟩

theorem gap (s : Pose S i) (a : S.Hit i x y)
    (wide : 4*c*h ≤ θ*dist (stretch N θ (S.Q i x)) (stretch N θ (S.Q i y))) :
    c*h ≤ ‖(S.L x).p-(S.L y).p‖ := by
  have t := wide.trans (stretched_chord (S.L x) (S.L y) p.pt p.e (S.X i)
    (p.close a.mem a.left) (p.close a.mem a.right))
  change _ ≤ ‖(S.L x).p-(S.L y).p‖+θ*(‖S.Q i x‖+‖S.Q i y‖) at t
  linarith only [t,mul_le_mul_of_nonneg_left (add_le_add (s.size _ a.left) (s.size _ a.right))
    p.pt.le,p.narrow _ s.mem,mul_pos p.tune.pc p.ph]

end Body

end
end Voronoi.Ribbon

