import Voronoi.Exponent.MixedPoint

/-!
# Comparing every vertical difference with the largest one

Take P from the small endpoint of the maximizing edge. At a win
of any edge, compare with this one label. Conversely, at a win
of the maximizing edge, compare with every large endpoint.
-/

namespace Voronoi.Exponent.Mixed

open Height Finset Nearest

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {N : E} {q : ℕ} {G : TestGraph S q}
variable {C c η ξ t H P : ℝ} {a b : Site E} {r : Ratios C c η}
variable {i : Finset S.label} {e : G.edge}

noncomputable def top (N : E) (G : TestGraph S q) (e : G.edge) := z N (G.A (G.l e)).p

structure Comparable (G : TestGraph S q) (N : E) (r : Ratios C c η) (H P : ℝ) : Prop where
  pos : 0 < H
  lower : ∀ e, r.lower*H ≤ difference N G e
  upper : ∀ e, difference N G e ≤ H
  small : ∀ a, |offset N H P (G.A a)| ≤ r.upper
  large : ∀ b, |offset N H P (G.B b)| ≤ r.upper

namespace Context

variable (d : Context G N r ξ)
include d

theorem upper (m : Marked G N ξ e i) (x : G.I) :
    z N (G.A x).p - z N (G.B (G.m e)).p ≤ 2*difference N G e := by
  have hi := m.1.mem
  have win : (G.A x).score (S.X i) ≤ (G.A (G.l e)).score (S.X i) :=
    (S.s.mark _ hi).wins.win m.1.left _
  rw [decompose d.axis.unit,decompose d.axis.unit] at win
  have g : (r.θ*S.rad N i)^2/4 ≤ S.Z N i*difference N G e :=
    (by linarith only [sq_nonneg (r.θ*S.rad N i)] :
      (r.θ*S.rad N i)^2/4 ≤ (r.θ*S.rad N i)^2).trans (d.gap_bound m).1
  exact maximum_offset (d.axis.alt hi) (d.small_square m.1) (d.rest hi (m.2.1 _))
    (d.rest hi (m.2.1 _)) g win

theorem at_peak (m : Marked G N ξ e i) {u : E}
    (near : ∀ j, Nearby N u (G.B j) (S.rad N i) (difference N G e) ξ) (j : G.J) :
    (r.θ*S.rad N i)^2 ≤ ((G.B j).station (S.X i))^2 := by
  let t := S.rad N i
  have p := d.pos m.1.mem
  have ph := d.gap_pos m
  have f := d.polar m.1.mem ph
  have bd : |difference N G e*S.Z N i/t^2| ≤ r.B^2 := by
    rw [abs_of_pos (div_pos (mul_pos ph (d.axis.alt m.1.mem)) (pow_pos p 2)),
      div_le_iff₀ (pow_pos p 2),mul_comm,← mul_pow]
    exact (d.gap_bound m).2
  have err (b : G.J) := (near b).station (w:=S.T N i) f
    (by rw [sub_self,norm_zero]; exact d.fine.pos.le) bd
  have loss : (r.B^2+2)*ξ ≤ r.θ := by
    linarith only [d.fine.linear,d.fine.smaller,r.pt,mul_nonneg (sq_nonneg r.B) d.fine.pos.le]
  have sep : |(G.B (G.m e)).station (S.X i)/t - (G.B j).station (S.X i)/t| ≤ 2*r.θ := by
    have a := abs_le.mp ((err (G.m e)).trans loss)
    have b := abs_le.mp ((err j).trans loss)
    change |(G.B (G.m e)).station (S.X i)/S.rad N i - (G.B j).station (S.X i)/S.rad N i| ≤ _
    rw [abs_le]
    constructor <;> linarith only [a.1,a.2,b.1,b.2]
  rw [← sub_div,abs_div,abs_of_pos p,div_le_iff₀ p] at sep
  rw [← sq_abs ((G.B j).station _)]
  apply pow_le_pow_left₀ (mul_pos r.pt p).le
  linarith only [d.large_station m,sep,
    abs_sub_abs_le_abs_sub ((G.B (G.m e)).station (S.X i)) ((G.B j).station (S.X i))]

theorem lower (m : Marked G N ξ e i) {u : E}
    (near : ∀ j, Nearby N u (G.B j) (S.rad N i) (difference N G e) ξ) (j : G.J) :
    2*r.lower*difference N G e ≤ top N G e - z N (G.B j).p := by
  have hi := m.1.mem
  have win : (G.B j).score (S.X i) ≤ (G.A (G.l e)).score (S.X i) :=
    (S.s.mark _ hi).wins.win m.1.left _
  rw [decompose d.axis.unit,decompose d.axis.unit] at win
  have a := (abs_le.mp (d.rest hi (m.2.1 (G.l e)))).2
  have b := (abs_le.mp (d.rest hi (m.2.2 j))).1
  have low : (r.θ*S.rad N i)^2/4 ≤ S.Z N i * (top N G e - z N (G.B j).p) := by
    unfold top Sample.Z
    linarith only [d.small_square m.1,d.at_peak m near j,a,b,win,
      sq_nonneg (r.θ*S.rad N i)]
  apply (mul_le_mul_iff_right₀ (d.axis.alt hi)).mp
  have high := mul_le_mul_of_nonneg_left (d.gap_bound m).2 (show 0 ≤ 2*r.lower by
    have := r.lower_pos
    positivity)
  have f : 2*r.lower*(r.B*S.rad N i)^2 = (r.θ*S.rad N i)^2/4 := by
    have := r.bpos
    rw [Ratios.lower]
    field_simp
    ring
  rw [f] at high
  linarith only [high,low]

theorem compare (m : Marked G N ξ e i) {u : E}
    (near : ∀ j, Nearby N u (G.B j) (S.rad N i) (difference N G e) ξ)
    (peak : ∀ f, difference N G f ≤ difference N G e)
    (all : ∀ f, ∃ j, Marked G N ξ f j) :
    Comparable G N r (difference N G e) (top N G e) := by
  let H := difference N G e
  let P := top N G e
  have ph := d.gap_pos m
  have hh := mul_pos r.lower_pos ph
  have bounds (f) :
      2*r.lower*H ≤ P-z N (G.B (G.m f)).p ∧
        P-z N (G.B (G.m f)).p ≤ 2*difference N G f := by
    obtain ⟨j,hj⟩ := all f
    exact ⟨d.lower m near _,d.upper hj _⟩
  have norm (X : ℝ) (p : |X-P| ≤ 2*H) : |(X-P)/H| ≤ r.upper := by
    rw [abs_div,abs_of_pos ph,div_le_iff₀ ph]
    exact p.trans (mul_le_mul_of_nonneg_right r.upper_bd ph.le)
  refine ⟨ph,fun f => ?_,peak,?_,?_⟩
  · have g := (bounds f).1.trans (bounds f).2
    change r.lower*H ≤ _
    linarith only [g]
  · intro a
    obtain ⟨f,rfl⟩ := G.usedL a
    apply norm
    have w := (bounds f).1
    have v := (bounds f).2
    have k : difference N G f = z N (G.A (G.l f)).p-z N (G.B (G.m f)).p := rfl
    have j : difference N G f ≤ H := peak f
    have u : 0 < r.lower*H := hh
    rw [abs_le]
    constructor <;> linarith only [w,v,k,j,u,show 0 < H from ph]
  · intro b
    obtain ⟨f,rfl⟩ := G.usedR b
    apply norm
    have u : 0 < r.lower*H := hh
    rw [abs_le]
    constructor <;> linarith only [(bounds f).1,(bounds f).2,u,show difference N G f ≤ H from peak f,
      show 0 < H from ph]

theorem heights (p : Comparable G N r H P) (m : Marked G N ξ e i) :
    2*r.lower ≤ H*S.Z N i / S.rad N i^2 ∧ H*S.Z N i / S.rad N i^2 ≤ r.upper/2 := by
  have hi := m.1.mem
  have z := d.axis.alt hi
  have t := d.pos hi
  obtain ⟨le,ge⟩ := d.gap_bound m
  constructor
  · rw [le_div_iff₀ (pow_pos t 2)]
    linarith only [mul_le_mul_of_nonneg_right r.lower_bd (sq_nonneg (S.rad N i)),le,
      mul_le_mul_of_nonneg_left (p.upper e) z.le]
  · have step := mul_le_mul_of_nonneg_left (p.lower e) z.le
    rw [Ratios.upper,div_le_div_iff₀ (pow_pos t 2) (by norm_num),
      div_mul_eq_mul_div,le_div_iff₀ r.lower_pos]
    linarith only [ge,step]

end Context

theorem Context.hit {S : Sample E} {G : TestGraph S q} {e : G.edge} {i : Finset S.label}
    (d : Context G N r ξ) (p : Comparable G N r H P) (m : Marked G N ξ e i) {v : E} {ε : ℝ}
    (ang : ‖S.T N i-v‖ ≤ ε) :
    Hit G.A G.B (G.l e) (G.m e) N v (S.rad N i) H r.lower r.upper ε := by
  obtain ⟨lo,hi⟩ := d.heights p m
  exact ⟨_,_,_,d.polar m.1.mem p.pos,ang,lo,hi,G.wins m.1⟩

end Voronoi.Exponent.Mixed
