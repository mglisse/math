import Voronoi.Travel.Outer
import Voronoi.Paths.Affine

/-!
# Selecting caps for the normals and the oriented lines
-/

namespace Voronoi.Travel

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}
variable {signs : Bool → Bool} {V₀ W₀ : R3} {B₀ : ℕ}
variable {p : Polar.Test R3 q χ} {g : Finset S.label → Finset S.label}
variable {z₀ : Finset S.label → R3} {b₁ : ℕ}
variable {r₁ : ℝ} {a₁ : Annuli b₁ K}

structure Window (p : Polar.Test R3 q χ) (S : Sample R3 χ) (T D c : ℝ)
    (a t : Finset S.label → ℝ) : Prop extends Paths.Measurements S a t where
  pos : 0 < D
  cost : 1000000*Width.cut p*D ≤ T
  short : ∀ i ∈ S.M, S.d i ≤ D
  small : ∀ i ∈ S.M, 64*a i ≤ c
  time : ∀ i ∈ S.M, T ≤ t i

theorem Window.thin (v : Window p S T D c a t) (h : Paths.Near S a) : Thin S T := by
  have large := mul_le_mul_of_nonneg_right (Width.pos_cut p) v.pos.le
  have pt : 0 < T := by linarith only [v.cost,large,v.pos]
  have small (i) (m : i ∈ S.M) : T*a i ≤ S.d i :=
    (mul_le_mul_of_nonneg_right (v.time _ m) (v.pa _ m).le).trans_eq (v.size _ m).symm
  refine ⟨pt,fun i m => ?_,?_,?_⟩
  · linarith only [v.short _ m,v.cost,large,v.pos]
  · intro i m x k y l
    linarith only [mul_le_mul_of_nonneg_left (v.toMeasurements.across m k l) pt.le,
      mul_le_mul_of_nonneg_right (small _ m) (S.positive_d _ m).le]
  intro i m x k y l
  linarith only [mul_le_mul_of_nonneg_left (h _ m _ k _ l) pt.le,small _ m]

def Directed (P : Angles χ) (c : ℝ) (S : Sample R3 χ) :=
  ∃ T D a t U, Window (P.atQ 0) S T D c a t ∧ Cap S U ∧ Paths.Near S a

theorem directed_at {j₀ : ℕ} (V : Motion χ) (P : Angles χ)
    (pv : Agreement.Bound j₀ (V.price V.need)) (pz : Agreement.Bound j₀ P.labels) (u : Setup c ε η J)
    (low : 100*c ≤ (P.atQ 0).δ) : Guard.Bound (χ:=χ) (Directed P c) (Agreement.Bound j₀) := by
  refine by_normals u (outer_at V P pv pz) ?_ ?_
  · rintro S ⟨T,D,a,t,U,v,_⟩ i m
    linarith only [v.toMeasurements.short m,
      mul_le_mul_of_nonneg_right (v.small _ m) (S.positive_r _ m).le,
      mul_pos (v.pa _ m) (S.positive_r _ m)]
  rintro S ⟨T,D,a,t,U,v,h,l⟩ I sub cap bands
  refine ⟨T,D,U,(v.thin l).strides.sub sub,⟨h.unit,fun _ m => h.near _ (sub m)⟩,v.pos,v.cost,
    fun _ m => v.short _ (sub m),?_,?_⟩
  · intro i m j b e
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [u.high]) (S.positive_r _ (sub m)).le)
      (bands i m j b e)
  intro i m x k j b y d
  exact (cap i m x k j b y d).trans (show c ≤ (P.atQ 0).δ/8 by linarith only [u.pos,low])

theorem directed (V : Motion χ) (P : Angles χ) (u : Setup c ε η J)
    (low : 100*c ≤ (P.atQ 0).δ) : Guard.Bound (χ:=χ) (Directed P c) := 
  (directed_at V P (V.slow _).iterated P.slow.iterated u low).classical_rate

theorem limited_at {j₀ : ℕ} (V : Motion χ) (P : Angles χ)
    (pv : Agreement.Bound j₀ (V.price V.need)) (pz : Agreement.Bound j₀ P.labels) (u : Setup c ε η J)
    (low : 100*c ≤ (P.atQ 0).δ) :
    Guard.Bound (χ:=χ) (fun S => ∃ T D a t, Window (P.atQ 0) S T D c a t) (Agreement.Bound j₀) := by
  refine Paths.by_direction (directed_at V P pv pz u low) u.pos u.cap ?_
  rintro S ⟨T,D,a,t,v⟩
  refine ⟨a,t,v.toMeasurements,v.small,?_⟩
  intro I sub N e near _ h
  refine ⟨T,D,a,t,N,⟨(v.toMeasurements.sub sub).face N,v.pos,v.cost,
    fun _ m => v.short _ (sub m),fun _ m => v.small _ (sub m),fun _ m => v.time _ (sub m)⟩,
      ⟨e,?_⟩,h⟩
  intro i m x k
  let V := ((S.L x).face N).u
  change 3 ≤ 4*inner ℝ N V
  have z := real_inner_le_norm N (N-V)
  rw [inner_sub_right,real_inner_self_eq_norm_sq,e,norm_sub_rev] at z
  have w : ‖V-N‖ ≤ c/2 := near i m x k
  linarith only [w,z,u.tiny]

theorem limited (V : Motion χ) (P : Angles χ) (u : Setup c ε η J)
    (low : 100*c ≤ (P.atQ 0).δ) :
    Guard.Bound (χ:=χ) (fun S => ∃ T D a t, Window (P.atQ 0) S T D c a t) := 
  (limited_at V P (V.slow _).iterated P.slow.iterated u low).classical_rate

end
end Voronoi.Travel
