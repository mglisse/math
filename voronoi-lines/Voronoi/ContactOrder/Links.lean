import Voronoi.ContactOrder.Scene

/-!
# Transport along at most two incident chords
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

/-- An edge reached from f in two steps through a comparable chord.
A step may have the same edge at its two ends. -/
structure Link (P : ListData S b K) (H : Finset (Edge S)) (f e : Edge S) : Prop where
  mem : e ∈ H
  longer : P.D f ≤ P.D e
  via : ∃ w ∈ H, P.D f ≤ P.D w ∧ P.D w ≤ 2*P.D f ∧
    (∃ i, side i f = side i w) ∧ (∃ j, side j w = side j e)

theorem Link.direct (h : f ∈ H) (p : 0 < P.D f) (l : e ∈ H)
    (s : side a f = side a e) (b : P.D f ≤ P.D e) : Link P H f e :=
  ⟨l,b,f,h,le_rfl,by linarith only [p],⟨a,rfl⟩,⟨a,s⟩⟩

theorem h_diff (unit : ‖N‖ = 1) (X) : ‖Height.h N X‖ ≤ ‖X-N‖ := by
  have t := h_bound unit (X-N)
  rw [map_sub,horizontal N N,alt,real_inner_self_eq_norm_sq,unit,one_pow,one_smul,
    sub_self,sub_zero] at t
  exact t

theorem ListData.Valid.normals (u : P.Valid H L) (m : e ∈ H) (a i) :
    ‖P.N e a-P.N e i‖ ≤ P.D e := by
  rcases Bool.eq_or_eq_not i a with f|f
  · rw [f,sub_self,norm_zero]; exact (u.positive m).le
  rw [f]; exact u.across m _

namespace Scene
variable (u : Scene P H L η c f o g)
include u

theorem step (h : e ∈ H) (m : w ∈ H) (p : side a e = side a w)
    (d : P.D f ≤ P.D e) (l : P.D f ≤ P.D w) (t : ‖P.N e a-g.N‖ ≤ 4*P.D f) :
    ‖Height.h g.N (P.Y w-P.Y e)‖ ≤ 64*P.A.core ∧
    |Height.z g.N (P.Y w-P.Y e)| * P.D f ≤ 20*P.A.core := by
  have y := u.difference m h p.symm l d
  let V := (P.r0 w-P.r0 e) • P.N e a
  have near : ‖P.Y w-P.Y e-V‖ ≤ 3*P.A.core := u.advance h m p
  have x := (h_bound g.normN _).trans near
  have n := (norm_sub_norm_le (Height.h g.N (P.Y w-P.Y e)) (Height.h g.N V))
  rw [map_sub] at x
  have z := norm_sub_norm_le (P.Y w-P.Y e) V
  unfold V at n z x
  rw [map_smul] at x
  rw [map_smul,norm_smul,Real.norm_eq_abs] at n
  rw [norm_smul,Real.norm_eq_abs,u.unit h,mul_one] at z
  constructor
  · linarith only [x,n,y,P.A.core_pos,
      mul_le_mul_of_nonneg_left ((h_diff g.normN _).trans t) (abs_nonneg (P.r0 w-P.r0 e))]
  have v := z_bound g.normN (P.Y w-P.Y e)
  have w' : |Height.z g.N (P.Y w-P.Y e)| ≤ 3*P.A.core+|P.r0 w-P.r0 e| := by
    linarith only [v,z,near]
  linarith only [mul_le_mul_of_nonneg_right w' (u.positive u.root).le,y,P.A.core_pos,
    mul_le_mul_of_nonneg_left (u.cap f u.root) P.A.core_pos.le]

theorem first_normal (m : w ∈ H) (s : P.D w ≤ 2*P.D f)
    (p : side a f = side a w) (i) : ‖P.N w i-g.N‖ ≤ 4*P.D f := by
  rw [u.axis]
  linarith only [norm_sub_le_norm_sub_add_norm_sub (P.N w i) (P.N w a) (P.N f o),
    norm_sub_le_norm_sub_add_norm_sub (P.N w a) (P.N f a) (P.N f o),
    u.normals m i a,u.normals u.root a o,(u.adjacent_at m u.root p.symm).2,
    u.within u.root,s]

theorem linked (p : Link P H f e) :
    ‖Height.h g.N (P.Y e-P.Y f)‖ ≤ 128*P.A.core ∧
    |Height.z g.N (P.Y e-P.Y f)| * P.D f ≤ 40*P.A.core := by
  obtain ⟨w,m,l,r,⟨i,a⟩,⟨j,b⟩⟩ := p.via
  have x := u.step u.root m a le_rfl l (u.first_normal u.root
    (by linarith only [u.positive u.root]) (a:=i) rfl i)
  have y := u.step m p.mem b l p.longer (u.first_normal m r a j)
  rw [← sub_add_sub_cancel (P.Y e) (P.Y w) (P.Y f),map_add,map_add]
  constructor
  · exact (norm_add_le _ _).trans (by linarith only [x.1,y.1])
  exact (mul_le_mul_of_nonneg_right (abs_add_le _ _) (u.positive u.root).le).trans
    (by linarith only [x.2,y.2])

theorem linked_normal (p : Link P H f e) (a) : ‖P.N e a-g.N‖ ≤ 6*P.D e := by
  obtain ⟨w,m,l,r,⟨i,q⟩,⟨j,b⟩⟩ := p.via
  linarith only [norm_sub_le_norm_sub_add_norm_sub (P.N e a) (P.N e j) g.N,
    norm_sub_le_norm_sub_add_norm_sub (P.N e j) (P.N w j) g.N,
    u.normals p.mem a j,(u.adjacent_at p.mem m b.symm).2,u.first_normal m r q j,
    u.within u.root,p.longer]

end Scene

end
end Voronoi.ContactOrder
