import Voronoi.OutwardRows.Graph

/-!
# Opposite displacements in narrow cones
-/

namespace Voronoi.OutwardRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression Towers LocalLists StationWalks ContactOrder OpposedRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F H W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N O P Q B : R3} {t : Fin b ↪o Fin n} {σ : Bool → Bool}
variable {f : Frame R3} {I I' : Finset S.label} {l l' : S.label}

variable {M A R t u : ℝ} {Y X : R3}

structure Ray (U O P : R3) (t : ℝ) : Prop where
  pos : 0 < t
  near : ‖P-O-t • U‖ ≤ t/4

theorem Ray.read (p : Ray U O P t) (v : ‖N‖ = 1) :
    |inner ℝ P N - inner ℝ O N - t * inner ℝ U N| ≤ t/4 := by
  have a := abs_real_inner_le_norm (P-O-t • U) N
  rw [v,mul_one,inner_sub_left,inner_sub_left,real_inner_smul_left] at a
  exact a.trans p.near

theorem step (l : Ray f.e O P t) (r : Ray (-f.e) O Q u)
    (a : inner ℝ O f.N ≤ inner ℝ X f.N)
    (b : inner ℝ X f.N ≤ inner ℝ O f.N+A)
    (c : inner ℝ P f.N+R/4 ≤ inner ℝ Y f.N)
    (large : 16*A ≤ R) (lt : 16*t ≤ R) (rt : 16*u ≤ R) :
    From f X O Y P Q := by
  have le := l.read f.norme
  have re := r.read f.norme
  have ln := l.read f.normN
  have rn := r.read f.normN
  rw [f.ee] at le
  rw [inner_neg_left,f.ee] at re
  rw [f.eN] at ln
  rw [inner_neg_left,f.eN] at rn
  have z : 5*t/4 < inner ℝ Y f.N-inner ℝ X f.N ∧
      5*u/4 < inner ℝ Y f.N-inner ℝ X f.N := by
    constructor <;> linarith only [b,c,large,lt,rt,l.pos,(abs_le.mp ln).1]
  refine ⟨a,?_,?_,?_,?_,?_,?_⟩
  · linarith only [l.pos,(abs_le.mp le).1]
  · linarith only [r.pos,(abs_le.mp re).2]
  · linarith only [l.pos,(abs_le.mp le).1,(abs_le.mp ln).2]
  · linarith only [r.pos,(abs_le.mp re).2,(abs_le.mp rn).2]
  · linarith only [z.1,(abs_le.mp le).2]
  · linarith only [z.2,(abs_le.mp re).1]

theorem normal_height (m : I ∈ S.M) (h : l ∈ I)
    (hi : 1/4 ≤ inner ℝ (normal S I l) f.N) :
    inner ℝ (S.Q I l) f.N + S.r I/4 ≤ inner ℝ (S.X I) f.N ∧
    inner ℝ (S.X I) f.N ≤ inner ℝ (S.Q I l) f.N + S.r I := by
  have t := real_inner_le_norm (normal S I l) f.N
  rw [f.normN,norm_normal m h,one_mul] at t
  rw [center m l,inner_add_left,real_inner_smul_left]
  have r := (S.positive_r _ m).le
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hi r]
  · linarith only [mul_le_mul_of_nonneg_left t r]

theorem rays (p : Seen T V E L) (g : Gaps T V E) (pole : Pole S f.N)
    (read : ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z →
      ∀ i j, i < j → ∀ o, ∃ t u, Ray f.e (contact T i e o) (contact T j z false) t ∧
        Ray (-f.e) (contact T i e o) (contact T j z true) u ∧
        16*t ≤ S.r (T.X j z) ∧ 16*u ≤ S.r (T.X j z)) : Local T V E f := by
  intro a e m z w eq i j lt o
  obtain ⟨t,u,l,r,q,s⟩ := read a e m z w eq i j lt o
  have h := p.outer _ m i
  have y := p.outer _ w j
  have mem : T.label e o ∈ T.X i e := by cases o; exact h.left; exact h.right
  obtain ⟨b,v⟩ := normal_height (f:=f) h.mem mem (pole _ h.mem _ mem)
  have he := (normal_height (f:=f) y.mem y.left (pole _ y.mem _ y.left)).1
  refine step l r ?_ v he (g a _ m _ w eq _ _ lt) q s
  unfold contact
  linarith only [b,S.positive_r _ h.mem]

end
end Voronoi.OutwardRows
