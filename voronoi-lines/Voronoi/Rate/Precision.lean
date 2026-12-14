import Voronoi.Exponent.TallTest
import Voronoi.RealAlgebra.Paths

/-!
# Exponential precision suffices for arbitrary length short arcs
-/

namespace Voronoi.Rate

open RealAlgebra Polynomial Finset Filter Set
open scoped Classical Topology

variable {I J R S : Type*} [CommRing R] [CommRing S]
variable {A B : Type 1} {W : Type} [TopologicalSpace W]
variable {n m k : ℕ} {a b c d t x y z : ℝ}


open Exponent Exponent.Local

variable {K γ ξ δ r σ μ η ρ : ℝ} {a : ℕ → ℝ}

theorem resize (g : Samples 1 ξ δ c K r σ a) (pk : 0 < K) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ n : ℕ, ∃ b, Samples n ξ δ c K r (σ*ρ^n) b := by
  let ρ := ξ^2/8
  have pos := g.px
  have p : 0 < ρ := by unfold ρ; positivity
  have s : ρ ≤ 1 := by unfold ρ; nlinarith only [pos,g.tiny]
  let b (i : ℕ) := a 0*ρ^i
  have h := g.pos 0
  have small (i) : b i ≤ a 0 := mul_le_of_le_one_right h.le (pow_le_one₀ p.le s)
  have ant : Antitone b :=
    fun _ _ e => mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one p.le s e) h.le
  have bound (n i) (hi : i < n) (d : ℝ) (pd : 0 < d) (u : σ ≤ d*(a 0*c)/2) :
      σ*ρ^n ≤ d*(b i*c)/2 := by
    refine le_trans (mul_le_mul_of_nonneg_right u (pow_pos p n).le) ?_
    have t := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ant hi.le) g.pc.le) pd.le
    change d*(a 0*ρ^n*c) ≤ d*(b i*c) at t
    linarith only [t]
  refine ⟨ρ,p,s,fun n => ⟨b,g.pc,g.px,g.tiny,g.pd,mul_pos g.err (pow_pos p _),
    fun _ => mul_pos h (pow_pos p _),fun i => (small i).trans (g.unit _),
    fun i => (mul_le_mul_of_nonneg_right (small i) pk.le).trans (g.curve _),?_,
    fun i hi => bound n i hi _ g.pd (g.close 0 zero_lt_one),
    fun i hi => bound n i hi _ g.px (g.inner 0 zero_lt_one),?_⟩⟩
  · intro i
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (small i) pk.le)
      (by norm_num : (0:ℝ) ≤ 2)).trans (g.radius _)
  · intro i j ij
    have e : b (i+1) = b i*(ξ^2/8) := by simp only [b,pow_succ,ρ,mul_assoc]
    linarith only [e,ant (show i+1 ≤ j from ij)]

theorem resize_close (g : CloseUniform K γ ξ σ 1 a) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ n : ℕ, ∃ b, CloseUniform K γ ξ (σ*ρ^n) n b := by
  obtain ⟨δ,r,η,ε,h⟩ := g
  obtain ⟨ρ,p,s,t⟩ := resize h.list (zero_lt_one.trans_le h.big)
  refine ⟨ρ,p,s,fun n => ?_⟩
  obtain ⟨b,l⟩ := t n
  exact ⟨b,δ,r,η,ε,h.big,l,h.limit,h.target,h.width,h.tiny,h.small,h.axis,h.err,h.acc,h.narrow⟩

theorem resize_sep (g : Uniform K μ σ 1 a) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ n : ℕ, ∃ b, Uniform K μ (σ*ρ^n) n b := by
  obtain ⟨r,ξ,δ,η,ε,d,h⟩ := g
  obtain ⟨ρ,p,s,t⟩ := resize h.list (zero_lt_one.trans_le h.big)
  refine ⟨ρ,p,s,fun n => ?_⟩
  obtain ⟨b,l⟩ := t n
  exact ⟨b,r,ξ,δ,η,ε,d,h.big,h.pm,l,h.limit,h.target,h.acc,h.width,h.tiny,h.angle,
    h.pe,h.plane,h.align,h.grad⟩

theorem tall_precision (K : ℝ) (pc : 0 < c) :
    ∃ ξ ρ : ℝ, 0 < ξ ∧ 0 < ρ ∧ ρ ≤ 1 ∧ ∀ n : ℕ, Tall.Precision K c (ξ*ρ^n) n := by
  obtain ⟨ξ,px,g⟩ := Tall.precision K pc 1
  obtain ⟨J,μ,σ,γ,a,bj,len,b,coarse,sm,sep,L,η,δ,w,bd,len',d,fine,small⟩ := g ξ le_rfl
  obtain ⟨s,ps,ss,cs⟩ := resize_close b
  obtain ⟨t,pt,_,ct⟩ := resize_sep d
  let ρ := min s t
  have pr : 0 < ρ := lt_min ps pt
  have sz : ρ ≤ 1 := (min_le_left _ _).trans ss
  refine ⟨ξ,ρ,px,pr,sz,fun n => ?_⟩
  have le : ξ*ρ^n ≤ ξ := mul_le_of_le_one_right px.le (pow_le_one₀ pr.le sz)
  obtain ⟨a',b'⟩ := cs n
  obtain ⟨w',d'⟩ := ct n
  refine ⟨J,μ,_,γ,a',bj,len,b',by linarith only [coarse,le],?_,by linarith only [sep,le],
    L,η,_,w',bd,len',d',by linarith only [fine,le],?_⟩
  · exact mul_le_mul sm (pow_le_pow_left₀ pr.le (min_le_left _ _) _) (pow_pos pr _).le
      (px.le.trans sm)
  · exact mul_le_mul small (pow_le_pow_left₀ pr.le (min_le_right _ _) _) (pow_pos pr _).le
      (px.le.trans small)



open Mixed

theorem mixed_precision {C : ℝ} (r : Mixed.Ratios C c η) :
    ∃ ξ ρ : ℝ, 0 < ξ ∧ 0 < ρ ∧ ρ ≤ 1 ∧ ∀ n : ℕ,
    r.Fine (ξ*ρ^n) ∧ ∃ J μ σ a, Precision r.lower r.upper J μ σ (ξ*ρ^n) n a := by
  obtain ⟨J,μ,σ,a,u,p,g⟩ := precision r.lower_pos
    (by linarith only [r.upper_bd] : 1 ≤ r.upper) 1
  obtain ⟨ξ,px,ux,f⟩ := r.fine p
  have b := g ξ px.le ux
  obtain ⟨ρ,pr,s,h⟩ := resize_sep b.budget
  refine ⟨ξ,ρ,px,pr,s,fun n => ?_⟩
  have pos := mul_pos px (pow_pos pr n)
  have le : ξ*ρ^n ≤ ξ := mul_le_of_le_one_right px.le (pow_le_one₀ pr.le s)
  have t := g _ pos.le (le.trans ux)
  obtain ⟨a',v⟩ := h n
  refine ⟨⟨pos,le.trans f.tiny,(mul_le_mul_of_nonneg_left le (by positivity)).trans f.linear,
    by linarith only [le,f.quad]⟩,J,μ,_,a',t.margins,v,t.small,t.tiny,t.base,?_,t.error⟩
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right b.curve (pow_pos pr n).le)
  unfold heightErr scoreErr
  ring


end Voronoi.Rate
