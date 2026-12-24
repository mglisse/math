import Voronoi.Climb.Direct
import Voronoi.Plot.Goal

/-!
# The geometric pair tests in either orientation
-/

namespace Voronoi.Climb

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {b : Frame R3} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
variable {w w' : s.Cell → ℕ} {h F n₁ n₂ D₁ D₂ : ℕ}

theorem in_two (r : S.Hit i x y) : sorted (x,y) ∈ two ({x,y} : Finset S.label) := by
  rcases lt_or_gt_of_ne r.ne with h|h
  · simpa only [sorted,min_eq_left h.le,max_eq_right h.le,mem_two,mem_insert,
      mem_singleton,true_or,or_true,true_and] using h
  simpa only [sorted,min_eq_right h.le,max_eq_left h.le,mem_two,mem_insert,
    mem_singleton,true_or,or_true,true_and] using h

theorem ends {a : S.label × S.label} (m : a ∈ two ({x,y} : Finset S.label)) :
    a = (x,y) ∨ a = (y,x) := by
  obtain ⟨b,c,d⟩ := mem_two.mp m
  rw [mem_insert,mem_singleton] at b c
  rcases b with b|b <;> rcases c with c|c
  · exact (d.ne (b.trans c.symm)).elim
  · exact .inl (Prod.ext b c)
  · exact .inr (Prod.ext b c)
  exact (d.ne (b.trans c.symm)).elim

theorem swap (S : Sample R3 χ) (i : Finset S.label) (x y : S.label) :
    Powers.width S i x y = Powers.width S i y x := max_comm .. 

theorem reverse {b : Finset S.label → ℝ} (u : Leaps.Long S a b m i x y) :
    Leaps.Long S a b m i y x :=
  ⟨u.hit.symm,by rw [swap]; exact u.thick,by rw [length_comm]; exact u.span,u.root,u.large⟩

theorem long (f : Model S p) (m : i ∈ S.M) (e : Bool) :
    Leaps.Long S f.a f.root 68719476736 i (f.R.atEnd e i) (f.R.z i) := by
  refine ⟨f.roles.long m e,
    f.roles.thick f.data.hard (by norm_num) f.measured m e,
    f.roles.reach m e,?_,f.one_root m⟩
  rw [f.exact m,mul_comm,f.qa m]

theorem angle (f : Model S p) (m : i ∈ S.M) (e : Bool) :
    Bundle.gap (S.L (f.R.atEnd e i)).u (S.L (f.R.atEnd (!e) i)).u = f.sigma i := by
  have b := Soft.gap_eq (f.tiny_angle m)
  cases e
  · exact (Powers.symmetry S _ _).trans b
  exact b

theorem chord (f : Model S p) (i : Finset S.label) (e : Bool) :
    length S i (f.R.atEnd e i) (f.R.atEnd (!e) i) = f.len i := by
  cases e
  · rfl
  exact length_comm .. 

theorem side (f : Model S p) (i : Finset S.label) (e : Bool) :
    Powers.width S i (f.R.atEnd e i) (f.R.atEnd (!e) i) = f.width i := by
  cases e
  · rfl
  exact swap ..

theorem tiny (f : Model S p) (m : i ∈ S.M) (e : Bool) :
    Leaps.Tiny S f.a i (f.R.atEnd e i) (f.R.atEnd (!e) i) := by
  unfold Leaps.Tiny
  simp only [one_div]
  rw [angle f m,side f]
  have z := f.few m
  refine ⟨(mul_le_mul_of_nonneg_right
    (z.trans (pow_le_pow_right₀ (f.one m) (by decide : 100 ≤ 101))) (f.ps m).le).trans (f.slope m).le,?_⟩
  have pos : 0 ≤ f.width i := le_max_of_le_left (norm_nonneg _)
  exact (mul_le_mul z f.transverse pos (pow_nonneg (f.pq m).le _)).trans (f.thin m).le

theorem square (f : Model S p) (m : i ∈ S.M) : S.d i * f.len i ≤ Model.mid (S:=S) i^2 := by
  have h := (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 40 ≤ 300))
    (f.ph m).le).trans (f.fine m)
  have z := (mul_le_mul_of_nonneg_left (f.origin m)
    (by norm_num : (0:ℝ) ≤ 10^40)).trans h
  unfold Model.mid
  linarith only [mul_le_mul_of_nonneg_left z (S.positive_d _ m).le]

end
end Voronoi.Climb
