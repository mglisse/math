import Voronoi.RaySteps.Rise

/-!
# One station axis and one height direction
-/

namespace Voronoi.RaySteps

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression Towers LocalLists StationWalks ContactOrder OppositeRays
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F H W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N O P Q B : R3} {t : Fin b ↪o Fin n} {σ : Bool → Bool}
variable {f : Frame R3} {I I' : Finset S.label} {l l' : S.label}
variable {ε c₀ : ℝ} {w : Fin n → Z → Bool → ℝ}

theorem Approx.frame_of {δ : ℝ} (p : OppositeRays.Approx U P δ ε)
    (tiny : 10^6*ε ≤ 1) (u : ‖U‖ = 1) (n : ‖N‖ = 1) (o : inner ℝ N P = 0) :
    ∃ f : Frame R3, f.e = U ∧ 3/8 ≤ inner ℝ N f.N := by
  have v : 9/10*δ ≤ inner ℝ U P := by
    rw [real_inner_comm]
    linarith only [p.aligned u,mul_le_mul_of_nonneg_right tiny p.pos.le,p.pos]
  have z : 0 < inner ℝ U P := by linarith only [v,p.pos]
  obtain ⟨g,r,t,eq,_,w,h⟩ := Frame.euclidean.separated_axes u n o
    (by rw [abs_of_pos z]; exact z) 0
  rw [abs_of_pos z] at h
  have pos := nonneg_of_mul_nonneg_left (z.trans_le h).le (show 0 < ‖P‖ by
    by_contra! a
    have e := real_inner_le_norm U P
    rw [u,one_mul] at e
    linarith only [a,e,z])
  have b : ‖P‖ ≤ 11/10*δ := by
    have d := norm_le_norm_sub_add P (δ • U)
    rw [norm_smul,u,Real.norm_of_nonneg p.pos.le] at d
    linarith only [d,p.near,mul_le_mul_of_nonneg_right tiny p.pos.le,p.pos]
  refine ⟨Vane.rotate g,eq,?_⟩
  change 3/8 ≤ inner ℝ N g.T
  rw [w.eq,inner_add_left,real_inner_smul_left,real_inner_smul_left,g.TT,g.NT]
  apply le_of_mul_le_mul_right _ p.pos
  linarith only [v,h,mul_le_mul_of_nonneg_left b pos,p.pos]

def Cap (T : Table S Z n) (E : Finset Z) :=
  ∀ e ∈ E, ∀ i, ∀ z ∈ E, ∀ j, ‖normalAt T i e-normalAt T j z‖ ≤ 1/8

def High (T : Table S Z n) (E : Finset Z) (N : R3) :=
  ∀ e ∈ E, ∀ i, 1/4 ≤ inner ℝ (normalAt T i e) N

theorem Rays.frame (p : Rays T V E L U w ε) (m : e ∈ E) (lt : i < j)
    (c : Cap T E) : ∃ f : Frame R3, f.e = U ∧ High T E f.N := by
  have r := p.lens m m (a:=false) rfl lt
  have v := r.first
  change OppositeRays.Approx U _ _ _ at v
  obtain ⟨f,eq,l⟩ := Approx.frame_of v p.tiny p.unit (norm_normal r.new r.left)
    (by rw [real_inner_comm]; exact orth_foot ..)
  change 3/8 ≤ inner ℝ (normalAt T j e) f.N at l
  refine ⟨f,eq,?_⟩
  intro z a k
  have b := real_inner_le_norm (normalAt T j e-normalAt T k z) f.N
  rw [f.normN,mul_one,inner_sub_left] at b
  linarith only [c e m j z a k,b,l]

end
end Voronoi.RaySteps
