import Voronoi.ContactOrder.Codes

/-!
# A transverse frame based at a short reference chord
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

variable {d₀ : ℕ}
variable {S : Sample R3 (some d₀)} {i j l : Finset S.label} {x y : S.label}
variable {b n k q L C h m : ℕ} {R K ε s t d r δ η : ℝ}
open Endpoint Timeline
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}

open Height
variable {f v : Edge S} {c o j' : Bool} {g : Frame R3} {O N X Y T : R3} {ρ ξ ζ ω θ : ℝ}

/-- The end c measures the length of the motion on every edge.
The end o at the reference edge f supplies the origin for the feet. -/
structure Scene (P : ListData S b K) (H : Finset (Edge S)) (L : ℕ) (η : ℝ)
    (c : Bool) (f : Edge S) (o : Bool) (g : Frame R3) : Prop extends Coded P H L η where
  colors : roles H
  perp : transverse P H η c
  cap : ∀ e ∈ H, P.D e ≤ 1/10000
  tiny : η ≤ 1/1000000
  root : f ∈ H
  axis : g.N = P.N f o
  along : ∀ e ∈ H, ∀ k, ‖P.ray e k c-g.T‖ ≤ 10*η
  facing : ∀ e ∈ H, 1/2 ≤ inner ℝ g.e (P.chordDir e o)

theorem Coded.flat (u : Coded P H L η) (p : transverse P H η c)
    (cap : P.D f ≤ 1/10000) (r : f ∈ H) (o : Bool) (k) :
    |inner ℝ (P.ray f k c) (P.N f o)| ≤ 2*η := by
  let V := P.ray f k c
  have t := u.alt_move r k c
  conv at t => lhs; arg 1; lhs; rw [u.ray_eq r k c]
  rw [real_inner_smul_left,abs_mul,abs_of_nonneg (norm_nonneg _),sq] at t
  have h : |inner ℝ V (P.N f c)| ≤ η :=
    (le_of_mul_le_mul_left t (u.cost r k c)).trans
      ((u.reach r r k c).trans (mul_le_of_le_one_right u.good.le (cap.trans (by norm_num))))
  rcases Bool.eq_or_eq_not o c with m|m
  · rw [m]; exact h.trans (by linarith only [u.good])
  rw [m]
  have y := congrArg (inner ℝ V) ((u.normal_delta r c).symm.trans (u.chord_eq r c))
  change inner ℝ V _ = inner ℝ V _ at y
  rw [real_inner_smul_right,real_inner_smul_right,inner_sub_right] at y
  have d : |inner ℝ V (P.N f c)-inner ℝ V (P.N f (!c))| ≤ η := by
    refine le_of_mul_le_mul_left ?_ (u.pos r)
    rw [← abs_of_pos (u.pos r),← abs_mul,y,abs_mul,abs_of_pos (u.positive r),abs_of_pos (u.pos r)]
    linarith only [mul_le_mul cap (p f r k).1 (abs_nonneg _) (by norm_num),
      mul_le_mul_of_nonneg_right (u.start r).1 u.good.le,u.good]
  change |inner ℝ V _| ≤ _
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp d).1,(abs_le.mp d).2,(abs_le.mp h).1,(abs_le.mp h).2]

theorem Coded.scene (u : Coded P H L η) (colors : roles H) (p : transverse P H η c)
    (cap : ∀ e ∈ H, P.D e ≤ 1/10000) (tiny : η ≤ 1/1000000) (r : f ∈ H) (o : Bool) :
    ∃ g : Frame R3, Scene P H L η c f o g := by
  let k : Fin b := ⟨0,u.many⟩
  obtain ⟨T,ut,perp,near⟩ := Local.correct (u.unit_ray r k c) (u.unit r o)
    (by linarith only [tiny] : 2*η < 1) (u.flat p (cap f r) r o k)
  rw [real_inner_comm] at perp
  obtain ⟨g,n,t,pos⟩ := Frame.euclidean.with_axes (u.unit r o) ut perp (P.chordDir f o)
  refine ⟨g,u,colors,p,cap,tiny,r,n,?_,?_⟩
  · intro e h j
    rw [t]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (P.ray f k c) _).trans
      (by linarith only [near,u.directions c _ h _ r j k,u.good])
  have small : |inner ℝ (P.ray f k c) (P.chordDir f o)| ≤ 26*η := by
    rcases Bool.eq_or_eq_not o c with m|m
    · rw [m]; exact (p f r k).1
    rw [m,P.reverse,inner_neg_right,abs_neg]
    exact (p f r k).1
  have x := abs_real_inner_le_norm (P.ray f k c-T) (P.chordDir f o)
  rw [inner_sub_left,u.unit_chord r,mul_one] at x
  have y : |inner ℝ T (P.chordDir f o)| ≤ 30*η := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp x).1,(abs_le.mp x).2,
      (abs_le.mp small).1,(abs_le.mp small).2,near]
  have d := u.rise r o
  have pos' := div_pos (u.positive r) (u.pos r)
  have bd := div_le_self (u.positive r).le (u.start r).1
  have z : |inner ℝ (P.N f o) (P.chordDir f o)| ≤ 1/10000 := by
    rw [abs_le]; constructor <;> linarith only [d,pos',bd,cap f r]
  have l := g.norm_bound (P.chordDir f o)
  rw [u.unit_chord r,n,t,real_inner_comm g.e _,abs_of_nonneg pos,real_inner_comm T _,
    real_inner_comm (P.N f o) _] at l
  intro e h
  have a := abs_real_inner_le_norm g.e (P.chordDir f o-P.chordDir e o)
  rw [inner_sub_right,g.norme,one_mul] at a
  linarith only [l,y,z,tiny,(abs_le.mp a).2,u.axes o _ r _ h]

end
end Voronoi.ContactOrder
