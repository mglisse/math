import Voronoi.Exponent.MixedEstimates

/-!
# An actual mixed pair and its vertical difference

With the origin controlled by an earlier block, the two stations
are separated even at the last block. Its height can thus be used
to bound all the tilts on the intervening span.
-/

namespace Voronoi.Exponent

open Height Finset Nearest

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {N : E} {q : ℕ} {G : TestGraph S q}
variable {C c η ξ t H : ℝ} {a b : Site E} {r : Mixed.Ratios C c η}

namespace Nearest.Sample

noncomputable def rad (S : Sample E χ) (N : E) (i : Finset S.label) := ‖S.W N i‖

theorem flat (S : Sample E χ) (u : ‖N‖ = 1) (i) : z N (S.T N i) = 0 := by
  rw [T,Frame.direction,W,map_smul,Height.right u,smul_zero]

end Nearest.Sample

namespace Mixed

noncomputable def gap (N : E) (a b : Site E) := z N a.p - z N b.p

structure Context (G : TestGraph S q) (N : E) (r : Ratios C c η) (ξ : ℝ) : Prop where
  axis : Axis S N C
  away : Away S N c
  fine : r.Fine ξ
  small : ∀ e, Tiny S r.δ (G.x e)
  large : ∀ e, Huge S η (G.y e)

def Short (G : TestGraph S q) (ξ t : ℝ) : Prop :=
  (∀ i, ‖(G.A i).p‖ ≤ ξ*t) ∧ (∀ j, ‖(G.B j).p‖ ≤ ξ*t)

theorem Short.grow {s : ℝ} (h : Short G ξ s) (p : 0 ≤ ξ) (g : s ≤ t) : Short G ξ t :=
  ⟨fun i => (h.1 i).trans (mul_le_mul_of_nonneg_left g p),
    fun j => (h.2 j).trans (mul_le_mul_of_nonneg_left g p)⟩

noncomputable def difference (N : E) (G : TestGraph S q) (e : G.edge) :=
  gap N (G.A (G.l e)) (G.B (G.m e))

def Marked (G : TestGraph S q) (N : E) (ξ : ℝ) (e : G.edge) (i : Finset S.label) :=
  S.Hit i (G.x e) (G.y e) ∧ Short G ξ (S.rad N i)

variable {i : Finset S.label} {e : G.edge}

namespace Context

variable (d : Context G N r ξ)
include d

theorem pos (hi : i ∈ S.M) : 0 < S.rad N i := d.away.pos r.pc hi

theorem cap (hi : i ∈ S.M) : C*S.d i ≤ r.B*S.rad N i := by
  have b := mul_le_mul_of_nonneg_right r.cap (S.positive_d i hi).le
  rw [mul_assoc] at b
  exact b.trans (mul_le_mul_of_nonneg_left (d.away _ hi) r.bpos.le)

theorem polar (hi : i ∈ S.M) (ph : 0 < H) :
    Polar N (S.X i) (S.T N i) (S.rad N i) H (H*S.Z N i / S.rad N i^2) := by
  have pt := d.pos hi
  refine ⟨d.axis.unit,d.away.unit r.pc hi,pt,ph,Frame.dir_eq pt,?_⟩
  change S.Z N i = _
  field_simp

theorem small_station (m : S.Hit i (G.x e) (G.y e)) :
    |(G.A (G.l e)).station (S.X i)| ≤ r.θ/4*S.rad N i := by
  apply ((G.A _).sizes _).2.trans
  apply (d.small e i m.mem m.left).trans
  have h := mul_le_mul_of_nonneg_right r.small (S.positive_d _ m.mem).le
  rw [mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_left (d.away _ m.mem)
    (div_nonneg r.pt.le (by norm_num)))

theorem large_station (m : Marked G N ξ e i) :
    3*r.θ*S.rad N i ≤ |(G.B (G.m e)).station (S.X i)| := by
  have hi := m.1.mem
  refine station_large ?_ (m.2.2 _) d.fine.smaller (d.pos hi)
  have f := mul_le_mul_of_nonneg_right r.large (S.positive_d _ hi).le
  rw [mul_assoc] at f
  have := r.pt
  exact (mul_le_mul_of_nonneg_left (d.axis.horizontal hi) (by positivity)).trans
    (f.trans (d.large e _ hi m.1.right))

theorem small_square (m : S.Hit i (G.x e) (G.y e)) :
    ((G.A (G.l e)).station (S.X i))^2 ≤ (r.θ*S.rad N i)^2/8 := by
  have a := pow_le_pow_left₀ (abs_nonneg _) (d.small_station m) 2
  rw [sq_abs] at a
  linarith only [a,sq_nonneg (r.θ*S.rad N i)]

theorem rest (hi : i ∈ S.M) (off : ‖a.p‖ ≤ ξ*S.rad N i) :
    |Mixed.rest N (S.X i) a| ≤ (r.θ*S.rad N i)^2/16 :=
  rest_bound d.axis.unit (d.pos hi) rfl off d.fine.tiny d.fine.quad

theorem gap_bound (m : Marked G N ξ e i) :
    (r.θ*S.rad N i)^2 ≤ S.Z N i*difference N G e ∧
    S.Z N i*difference N G e ≤ (r.B*S.rad N i)^2 := by
  have h := m.1
  have hi := h.mem
  let a := (r.θ*S.rad N i)^2
  have pa := pow_pos (mul_pos r.pt (d.pos hi)) 2
  have le : a ≤ 4*a := by linarith only [show 0 < a from pa]
  have small := (d.small_square h).trans (div_le_div_of_nonneg_right le
    (by norm_num : (0:ℝ) ≤ 8))
  have large := pow_le_pow_left₀ (by
    have := r.pt
    have := d.pos hi
    positivity) (d.large_station m) 2
  rw [sq_abs] at large
  have up := pow_le_pow_left₀ (abs_nonneg _)
    ((d.axis.data i hi _ h.right).station.trans (d.cap hi)) 2
  rw [sq_abs] at up
  have err := div_le_div_of_nonneg_right le (by norm_num : (0:ℝ) ≤ 16)
  have tie : (G.A (G.l e)).score (S.X i) = (G.B (G.m e)).score (S.X i) := h.tie
  rw [decompose d.axis.unit,decompose d.axis.unit] at tie
  have big : 4*a ≤ ((G.B (G.m e)).station (S.X i))^2 := by
    unfold a
    linarith only [large,pa]
  have u := offset_size (mul_pos (by norm_num : (0:ℝ) < 4) pa) small big up
    ((d.rest hi (m.2.1 (G.l e))).trans err)
    ((d.rest hi (m.2.2 (G.m e))).trans err) tie
  rw [mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)] at u
  exact u

theorem gap_pos (m : Marked G N ξ e i) : 0 < difference N G e :=
  pos_of_mul_pos_right ((pow_pos (mul_pos r.pt (d.pos m.1.mem)) 2).trans_le
    (d.gap_bound m).1) (d.axis.alt m.1.mem).le

end Context
end Mixed
end Voronoi.Exponent
