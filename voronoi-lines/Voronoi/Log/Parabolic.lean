import Voronoi.Log.FarArc
import Voronoi.Exponent.MixedGraph

/-!
# A single arc for every successful small graph containing the reference edge
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
open Set Nearest Local Height Mixed
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E} {G : TestGraph S q} {Z : TestGraph S q → Prop}
variable {u : Units E} {N v e₁ e₂ : E} {c K J H P ξ μ σ C η R : ℝ}
variable {x y : S.label} {D : ℕ} {a : ℕ → ℝ} {r : Mixed.Ratios C c η}

namespace Arc

theorem interval (d : Mixed.Precision c K J μ σ ξ n a) (seed : Frame E)
    (ph : 0 < H) (scale : u.A = u.B^2/H) (cap : H/u.B ≤ ξ) (shift : |u.base|/u.B ≤ ξ)
    (flat : z u.s.N v = 0) (unit : ‖v‖ = 1)
    (left : ∀ G, Z G → Mixed.Family u.s.N G.A e₁ u.base H K ξ (Icc u.B (2*u.B)))
    (right : ∀ G, Z G → Mixed.Family u.s.N G.B e₂ u.base H K ξ (Icc u.B (2*u.B)))
    (pin : ∀ G, Z G → Has G x y)
    (gap : c ≤ offset u.s.N H u.base (S.L x)-offset u.s.N H u.base (S.L y))
    (hits : ∀ G, Z G → ∀ t ∈ Icc u.B (2*u.B), ∀ e ∈ G.edges,
      Mixed.Hit G.A G.B (G.l e) (G.m e) u.s.N v t H c K ξ)
    (cuts : ∀ G : TestGraph S q, CutBound u.s (u.site ∘ G.A) (u.site ∘ G.B) G.edges G.l G.m D) :
    Panel Z (Fin n) (defects q D) := by
  refine Panel.nonempty ?_
  intro G₀ h₀
  have hb : u.B ∈ Icc u.B (2*u.B) := ⟨le_rfl,by linarith only [u.pb]⟩
  have pc := d.margins.positive
  let p := offset u.s.N H u.base (S.L x)
  let r := offset u.s.N H u.base (S.L y)
  let g := ((inner ℝ e₂ v)^2-(inner ℝ e₁ v)^2)/(2*(p-r))
  have den : 0 < 2*(p-r) := mul_pos (by norm_num) (pc.trans_le gap)
  have eq : 2*(p-r)*g = (inner ℝ e₂ v)^2-(inner ℝ e₁ v)^2 := mul_div_cancel₀ _ den.ne'
  have data (G) (vG : Z G) :
      Mixed.Role u G.A e₁ p H K ξ (2*scoreErr K ξ/c) ∧
      Mixed.Role u G.B e₂ r H K ξ (2*scoreErr K ξ/c) ∧
      ∀ t ∈ Icc u.B (2*u.B), ∀ e ∈ G.edges,
        WindowWin G.A G.B (G.l e) (G.m e) u.s.N v t H g ξ (heightErr c K (scoreErr K ξ)) ∧
        c ≤ g ∧ |g| ≤ K ∧ c^2 ≤ (inner ℝ e₂ v)^2-(inner ℝ e₁ v)^2 := by
    obtain ⟨z,ex,ey⟩ := pin G vG
    obtain ⟨lSeen,rSeen⟩ := present d unit G.usedLeft G.usedRight (hits G vG u.B hb)
    have lf := (left G vG).role pc lSeen (G.l z)
    have rt := (right G vG).role pc rSeen (G.m z)
    have e : G.A (G.l z) = S.L x := congrArg S.L ex
    have e' : G.B (G.m z) = S.L y := congrArg S.L ey
    rw [e] at lf
    rw [e'] at rt
    exact ⟨lf,rt,fun t ht y hy => (hits G vG t ht y hy).near d unit gap eq lf rt
      ((left G vG).param _ ht _) ((right G vG).param _ ht _)⟩
  obtain ⟨z,hz⟩ := G₀.exists_edge
  obtain ⟨l,r',all⟩ := data G₀ h₀
  obtain ⟨_,lo,hi,sep⟩ := all _ hb _ hz
  have atBase : Setting u v g H c K ξ := ⟨ph,scale,cap,shift,flat,unit,lo,hi⟩
  have low := sep.trans (chord_lower unit flat e₁ e₂ p r)
  have pm := (sq_pos_of_pos pc).trans_le low
  have up := chord_upper u.s.unit l.unit r'.unit unit l.size r'.size
  obtain ⟨perp,lm,rm⟩ := margins u.s.unit unit l.unit r'.unit flat l.hor r'.hor eq sep
  obtain ⟨lb,ub,size⟩ := d.margins.arc u.s.unit unit flat hi
  refine Distant.panel u.site d.budget seed (s:=u.s) (O:=Mixed.base u v g)
    (P:=residual u.s.N v e₁ g) (T:=residual u.s.N v e₂ g)
    (d.margins.chord.trans low) perp lb ub size ?_
  intro G h
  obtain ⟨lf,rt,win⟩ := data G h
  obtain ⟨_,_,_,_,_,_,b⟩ := d.budget
  exact ⟨interval_to_arc scale G.usedLeft G.usedRight (fun t ht y hy => (win t ht y hy).1)
      d.curve b.list.pos b.list.unit,
    lf.base_data atBase d.margins d.small d.tiny d.base pm up lm,
    rt.base_data atBase d.margins d.small d.tiny d.base pm up rm,cuts G⟩

end Arc

end Voronoi.Log
