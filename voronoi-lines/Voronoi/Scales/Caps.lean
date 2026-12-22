import Voronoi.Scales.Groups

/-!
# Common caps without a lower bound on the transverse unit
-/

namespace Voronoi.Scales

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {b d r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {a : ℝ → ℝ} {t : Finset S.label → ℝ} {A₀ : Finset R3} {g : Frame K A₀}
variable {m l₀' : ℕ}
variable {tag : Keys S n} {axis : Fin n → R3}

structure Thin (S : Sample R3 χ) (K c τ : ℝ) (a : ℝ → ℝ) (t : Finset S.label → ℝ) : Prop
    extends Marks S τ a t where
  law : Full K a
  small : ∀ i ∈ S.M, 64*a (t i) ≤ c

def Directed (K c τ : ℝ) (S : Sample R3 χ) :=
  ∃ a t, Thin S K c τ a t ∧ Aligned S c ∧ CloseDirs S a t

theorem directed (V : Motion χ) (P : Angles χ) (p : Setup c ε η J)
    (h : 100*c ≤ (P.atQ 0).δ) (l : 128000000*c ≤ τ) (K : ℝ) :
    Guard.Bound (χ:=χ) (Directed K c τ) := by
  refine by_normals p (grouped V P p h l K) ?_ ?_
  · rintro S ⟨a,t,m,_⟩ i mi
    linarith only [m.toMarks.short mi,
      mul_le_mul_of_nonneg_right (m.small _ mi) (S.positive_r _ mi).le,
      mul_pos (m.law.pos (m.pos _ mi)) (S.positive_r _ mi)]
  rintro S ⟨a,t,m,d,v⟩ I sub cap bands
  exact ⟨a,t,m.law,m.toMarks.sub sub,fun _ h => m.small _ (sub h),
    fun _ h _ x _ j => d _ (sub h) _ x _ (sub j),fun _ h => v _ (sub h),cap,bands⟩

theorem oriented (i : Site R3) (u : ‖U‖ = 1) (v : ‖V‖ = 1)
    (small : c ≤ 1) (close : dist V U ≤ c/4) (p : Bundle.gap i.u V ≤ c/4) :
    ‖(i.face U).u-V‖ = Bundle.gap i.u V := by
  have r : ‖(i.face U).u-U‖ ≤ c/2 := by
    rw [Bundle.face_gap _ u]
    linarith only [Bundle.gap_triangle i.u V U,p,close]
  have z : ‖(i.face U).u-V‖ ≤ 1 := by
    rw [← dist_eq_norm] at r ⊢
    linarith only [r,close,dist_triangle_right (i.face U).u V U,small]
  have f := pow_le_pow_left₀ (norm_nonneg _) z 2
  rw [norm_sub_sq_real,(i.face U).unit,v] at f
  have b : 0 ≤ inner ℝ (i.face U).u V := by linarith only [f]
  have e : ‖(i.face U).u-V‖^2 = Bundle.gap i.u V^2 := by
    rw [Bundle.gap_sq i.unit v,← (i.face_same U).angle,abs_of_nonneg b,
      norm_sub_sq_real,(i.face U).unit,v]
    ring
  exact le_antisymm (le_of_sq_le_sq e.le (Bundle.gap_nonneg ..))
    (le_of_sq_le_sq e.ge (norm_nonneg _))

theorem thin (cost : Guard.Bound (χ:=χ) (Directed K c τ)) (pc : 0 < c) (small : c ≤ 1) :
    Guard.Bound (χ:=χ) (fun S => ∃ a t, Thin S K c τ a t) := by
  have facing : Guard.Bound (χ:=χ) (fun S => ∃ N, Directed K c τ (Bundle.orient S N)) := by
    obtain ⟨f,s,h⟩ := cost
    exact ⟨f,s,fun S ⟨N,l⟩ => h (Bundle.orient S N) l⟩
  obtain ⟨n,r,f⟩ := mesh R3 1 (by positivity : 0 < c/4)
  refine facing.partition n ?_
  rintro S ⟨a,t,h⟩
  choose! V norm near using fun i m => h.toMarks.direction (i:=i) m (h.law.pos (h.pos _ m))
  let k := r ∘ V
  refine ⟨Fin n,k,(card_le_univ _).trans (by simp),?_⟩
  intro i mi
  have sub : (S.piece k i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  let L := fun x => ((S.L x).face (V i)).u
  have close (j) (m : j ∈ (S.piece k i).M) : dist (V j) (V i) ≤ c/4 := by
    rw [dist_eq_norm]
    exact (f _ _ (norm _ (sub m)).le (norm _ mi).le (mem_fiber.mp m).2).le
  have z (j) (m : j ∈ (S.piece k i).M) (x) (l : x ∈ j) :
      ‖L x-V j‖ ≤ 3*a (t j) ∧ ‖L x-V i‖ ≤ c/2 := by
    have d := near _ (sub m) _ l
    have w : Bundle.gap (S.L x).u (V j) ≤ c/4 := by
      linarith only [d,h.small _ (sub m),pc]
    have eq := oriented (S.L x) (norm _ mi) (norm _ (sub m)) small (close _ m) w
    refine ⟨eq.trans_le d,?_⟩
    unfold L
    rw [Bundle.face_gap _ (norm _ mi)]
    linarith only [Bundle.gap_triangle (S.L x).u (V j) (V i),w,close _ m]
  refine ⟨V i,a,t,⟨(h.toMarks.sub sub).face (V i),h.law,fun _ m => h.small _ (sub m)⟩,?_,?_⟩
  · intro j m x hx k n y hy
    change ‖L x-L y‖ ≤ c
    have b := norm_sub_le_norm_sub_add_norm_sub (L x) (V i) (L y)
    rw [norm_sub_rev (V i)] at b
    linarith only [b,(z _ m _ hx).2,(z _ n _ hy).2]
  intro j m x hx y hy
  change ‖L x-L y‖ ≤ 8*a (t j)
  have b := norm_sub_le_norm_sub_add_norm_sub (L x) (V j) (L y)
  rw [norm_sub_rev (V j)] at b
  linarith only [b,(z _ m _ hx).1,(z _ m _ hy).1,h.law.pos (h.pos _ (sub m))]

end
end Voronoi.Scales
