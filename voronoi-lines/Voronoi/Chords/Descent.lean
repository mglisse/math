import Voronoi.Chords.Offsets

/-!
# The angular test on a cluster with comparable direction gaps
-/

namespace Voronoi.Chords

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle Copies
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N T X Y U V W O : R3} {a b d m r s c θ τ ε δ σ h t A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}

variable {v₀ : S.label}

theorem allowance_pos (p : 0 < c) : 0 < allowance c := by unfold allowance; positivity

theorem descent (P : Angles χ) (q : ℕ) {W₀ : Table S ((P.atQ 0).b+2)}
    (p : Reserved S F W₀ c (P.atQ 0).δ B A K R) (lo : Below S F W₀ c)
    (step : request (c/400) (P.atQ 0).K ≤ R) (sub : ∀ ⦃x y⦄, G x y → F x y)
    (e : G x y) (f : F u v)
    (sl : Band (S:=S) F (slope S) (slope S u v)) (r : F z v₀)
    (box : Cluster S G c (width S z v₀) (S.L x).p) :
    Sparse univ G q (P.labels (levels S.n)) := by
  have a := ((p.sub sub).shift e).shorten step
  have pos : 0 < c/400 := by have := p.bound.pc; positivity
  have small : c/400 ≤ c/2 := by linarith only [p.bound.pc]
  have k : 0 < (P.atQ 0).K := by linarith only [(P.atQ 0).large]
  have g : Varying (c/2) (c/400) (slope S u v) (2*width S z v₀) a.steps := by
    refine ⟨?_,fun h => a.narrow h.property⟩
    intro t h
    obtain ⟨l,b⟩ := box.bound h.property
    have d := p.mixed f t
    have j := a.mixed h.property t
    refine tall j pos small d.ps d.turn (sl (sub h.property)).1 ?_ ?_ l b ?_
    · change _ ≤ c/2*slope S h.val.1 h.val.2
      linarith only [mul_le_mul_of_nonneg_left (sl (sub h.property)).2 p.bound.pc.le]
    · rw [moved_d]
      exact p.translated_tiny (sub e) (sub h.property) t
    rw [moved_d]
    exact (lo r (sub h.property) t).2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sl r).1 (allowance_pos pos).le) (p.mixed (sub h.property) t).pd.le)
  exact Varying.test_graph (S:=S.inUnits (S.L x).p one_pos) (F:=G) (z:=a.steps) P q g (falling pos (by linarith only [p.bound.cap]) (P.atQ 0).pos k)

theorem below_band (P : Angles χ) {W₀ : Table S ((P.atQ 0).b+2)}
    (p : Reserved S F W₀ c (P.atQ 0).δ B A K R) (lo : Below S F W₀ c)
    (step : request (c/400) (P.atQ 0).K ≤ R)
    (left : ∀ x y, π₀ (name x y) = x)
    (pack : Spatial.Packing (R3 × R3) (20000/c+1) n)
    (f : F u v) (sl : Band (S:=S) F (slope S) (slope S u v)) :
    Price π₀ name F (density (P.labels (levels S.n))*(2*(n*2))) := by
  obtain ⟨z,w,r,m⟩ := top (S:=S) ⟨_,_,f⟩ (width S)
  have pos := (p.mixed r 0).pw
  refine group_ends (S:=S) p.bound.pc left pack pos m ?_
  rintro G sub ⟨x,y,h⟩ near
  have b : Cluster S G c (width S z w) (S.L x).p :=
    ⟨p.bound.pc,p.bound.cap,pos,fun _ _ g => m (sub g),near,_,_,h,rfl⟩
  exact Price.sparse (descent P (levels S.n) p lo step sub h f sl r b) S.rank_size

end
end Voronoi.Chords
