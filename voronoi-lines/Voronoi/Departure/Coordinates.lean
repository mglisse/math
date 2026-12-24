import Voronoi.Departure.Width

/-!
# Changing the origin within the allowed width
-/

namespace Voronoi.Departure

open Finset Exponent Axial Reach
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j l y z : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f : Frame R3} {L : ι → Site R3} {Z : ι → R3} {G F : ι → ι → Prop}
variable {n m q k p D : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {P Q : Fin n → Prop} {s t x r w A H K ε δ : ℝ} {X Y O : R3}

open Book
variable {B : Book ι n} {u v o : Fin n} {U : ι → ι → ℝ}

theorem rebase (pr : 0 < r) (pt : 0 < t) (size : t ≤ 1) (pe : 0 < ε) (cap : ε ≤ 1/1000)
    (pw : 0 ≤ w) (scale : 1000000*w ≤ ε*(r*t)) (thin : |x| ≤ ε/1000000*t)
    (near : ‖X-r • f.V t x‖ ≤ 4*w) :
    ∃ s ∈ Set.Icc (t/4) (4*t), ∃ ρ y : ℝ, X = ρ • f.V s y ∧
      0 < ρ ∧ |y| ≤ ε*s ∧ 4*w ≤ ε*ρ*s := by
  let H := inner ℝ X f.N
  let D := inner ℝ X f.T
  let R := inner ℝ X f.e
  have small : 100*w ≤ r*t := by
    linarith only [scale,mul_le_mul_of_nonneg_right cap (mul_pos pr pt).le,pw]
  have move (v : R3) (unit : ‖v‖ = 1) :
      |inner ℝ X v-r*inner ℝ (f.V t x) v| ≤ 4*w := by
    rw [← real_inner_smul_left,← inner_sub_left]
    exact (abs_real_inner_le_norm _ _).trans (by rw [unit,mul_one]; exact near)
  have z := move _ f.normN
  have d := move _ f.normT
  have b := move _ f.norme
  rw [f.VN,mul_one,abs_le] at z
  rw [f.VT,abs_le] at d
  rw [f.Ve,abs_le] at b
  have a : r/2 ≤ H ∧ H ≤ 2*r := by
    unfold H
    constructor <;> linarith only [z.1,z.2,small,pr,mul_le_of_le_one_right pr.le size]
  have e : r*t/2 ≤ D ∧ D ≤ 2*r*t := by
    unfold D
    constructor <;> linarith only [d.1,d.2,small,mul_pos pr pt]
  have pos := (half_pos pr).trans_le a.1
  have pad := mul_le_mul_of_nonneg_left e.1 pe.le
  refine ⟨D/H,⟨?_,?_⟩,H,R/H,f.coordinates rfl pos,pos,?_,?_⟩
  · rw [le_div_iff₀ pos]
    linarith only [e.1,mul_le_mul_of_nonneg_right a.2 pt.le]
  · rw [div_le_iff₀ pos]
    linarith only [e.2,mul_le_mul_of_nonneg_right a.1 pt.le]
  · rw [abs_div,abs_of_pos pos,← mul_div_assoc,div_le_div_iff_of_pos_right pos,abs_le]
    have j := thin
    have l := mul_le_mul_of_nonneg_left (abs_le.mp j).1 pr.le
    have u := mul_le_mul_of_nonneg_left (abs_le.mp j).2 pr.le
    unfold R
    constructor <;> linarith only [b.1,b.2,pw,scale,l,u,pad]
  · rw [mul_assoc,mul_div_cancel₀ _ pos.ne']
    linarith only [pad,scale,pw]

namespace Book

/-- Change from the axis point Zᵢ to a nearby origin. Before the
bounded change, subtract the long part of the travel along e. -/
theorem Contact.coords (h : B.Contact u i X w t x r) (g : B.Valid) (mi : i ∈ B.V)
    (near : ‖O-B.Z i‖ ≤ 3*w) :
    ∃ s ∈ B.range u, ∃ ρ y : ℝ, X-O = ρ • B.f.V s y ∧
      0 < ρ ∧ |B.η*y| ≤ 1000*tolerance*s ∧ 4*w ≤ 1000*tolerance*ρ*s := by
  have pt := g.time (h.mem g)
  have pw : 0 ≤ w := by linarith only [near,norm_nonneg (O-B.Z i)]
  have scale : 1000000*w ≤ tolerance*(r*t) := by
    have e := h.scale
    unfold accuracy at e
    linarith only [e]
  have small : accuracy ≤ 1 := tiny.trans (by norm_num [tol])
  have small' : tolerance ≤ 1/1000 := tuned.tiny.trans (by norm_num [Axial.tol])
  let D := Departure.travel (B.L i) (B.Z i) X
  have shift : B.η * |D| ≤ w := by
    have d := mul_le_mul_of_nonneg_left (h.short g mi) g.pos.le
    have z := mul_le_mul_of_nonneg_left (((g.allow u t (h.mem g)).2.1).trans small) pw
    unfold D
    linarith only [d,z,pw]
  have move : ‖X-O-D • B.f.e-r • B.f.V t x‖ ≤ 4*w := by
    have a := travel_eq (B.L i) (B.Z i) X
    rw [g.base mi] at a
    have e : X-O-D • B.f.e-r • B.f.V t x =
        D • ((B.L i).u-B.f.e) + (B.Z i-O) := by
      rw [← h.ray.eq,Site.residual,smul_sub,← show (B.L i).foot X-B.Z i = D • (B.L i).u from a]
      abel
    rw [e]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,Real.norm_eq_abs,norm_sub_rev (B.Z i) O]
    linarith only [mul_le_mul_of_nonneg_left (g.cap mi) (abs_nonneg D),shift,near]
  obtain ⟨s,a,ρ,y,eq,p,narrow,z⟩ :=
    rebase h.ray.pr pt (g.end_time (h.mem g)) tuned.pos small' pw scale h.narrow move
  have ps : 0 < s := by linarith only [pt,a.1]
  have base := mul_pos (mul_pos tuned.pos p) ps
  refine ⟨s,⟨by linarith only [h.lower,a.1],by linarith only [h.upper,a.2]⟩,ρ,y+D/ρ,?_,p,?_,?_⟩
  · rw [← sub_add_cancel (X-O) (D • B.f.e),eq,Frame.V,Frame.V,add_smul y (D/ρ),
      ← add_assoc,smul_add ρ _ ((D/ρ) • B.f.e),smul_smul ρ (D/ρ),mul_div_cancel₀ _ p.ne']
  · rw [abs_mul,abs_of_pos g.pos]
    apply le_of_mul_le_mul_left _ p
    have v := mul_le_mul_of_nonneg_left (abs_add_le y (D/ρ)) (mul_pos p g.pos).le
    rw [abs_div,abs_of_pos p,mul_add,mul_assoc ρ B.η (|D|/ρ),
      ← mul_div_assoc B.η,mul_div_cancel₀ _ p.ne'] at v
    have o := mul_le_of_le_one_left (abs_nonneg y) (g.small.trans small)
    linarith only [v,mul_le_mul_of_nonneg_left (o.trans narrow) p.le,z,shift,base]
  · linarith only [z,base]

end Book

end
end Voronoi.Departure
