import Voronoi.Exponent.MixedSpan

/-!
# Horizontal representatives and the common mixed scale

The first choice of horizontal representatives uses an arbitrary
intermediate t. The estimates for them are valid throughout the
span. Only then do we compare the vertical differences.
-/

namespace Voronoi.Exponent.Mixed

open Height Finset Nearest

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E} {N : E} {q : ℕ} {G : TestGraph S q}
variable {C c η ξ t H P R : ℝ} {a b : Site E} {r : Ratios C c η}

theorem projected (unit : ‖N‖ = 1) (p : 0 < ξ) (tiny : ξ ≤ 1/4) (pt : 0 < t)
    (ph : 0 < H) (cap : H/t ≤ ξ) (tilt : |rate N t H a| ≤ ξ) :
    ∃ e, ‖e‖ = 1 ∧ z N e = 0 ∧ ‖h N a.u-e‖ ≤ ξ/2 := by
  rw [rate,abs_div,abs_of_pos ph,div_le_iff₀ ph,abs_mul,abs_of_pos pt] at tilt
  have v : |z N a.u| ≤ ξ/4 := by
    apply (mul_le_mul_iff_right₀ pt).mp
    linarith only [tilt,mul_le_mul_of_nonneg_left ((div_le_iff₀ pt).mp cap) p.le,
      mul_le_mul_of_nonneg_right tiny (mul_pos p pt).le]
  have u := abs_norm_sub_norm_le (h N a.u) a.u
  rw [a.unit,horizontal,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
    Real.norm_eq_abs,unit,mul_one] at u
  change |‖h N a.u‖-1| ≤ _ at u
  have w : 0 < ‖h N a.u‖ := by linarith only [(abs_le.mp u).1,v,tiny]
  refine ⟨_,Frame.dir_unit w,?_,?_⟩
  · rw [Frame.direction,map_smul,Height.right unit,smul_zero]
  · have eq : h N a.u - Frame.direction (h N a.u) =
        (‖h N a.u‖-1) • Frame.direction (h N a.u) := by
      rw [sub_smul,one_smul,← Frame.dir_eq w]
    rw [eq,norm_smul,Real.norm_eq_abs,Frame.dir_unit w,mul_one]
    linarith only [u,v,p]

def Cluster {α : Type} (A : α → Site E) (ξ : ℝ) :=
  ∀ i j, ‖(A i).u-(A j).u‖ ≤ ξ/2

theorem Cluster.choose {α : Type} {A : α → Site E} (g : Cluster A ξ) (i : α)
    (unit : ‖N‖ = 1) (p : 0 < ξ) (tiny : ξ ≤ 1/4) (pt : 0 < t)
    (ph : 0 < H) (cap : H/t ≤ ξ) (tilt : |rate N t H (A i)| ≤ ξ) :
    ∃ e, ‖e‖ = 1 ∧ z N e = 0 ∧ ∀ j, ‖h N (A j).u-e‖ ≤ ξ := by
  obtain ⟨e,ue,flat,bd⟩ := projected unit p tiny pt ph cap tilt
  refine ⟨e,ue,flat,?_⟩
  intro j
  have a := (h_bound unit _).trans (g j i)
  rw [map_sub] at a
  exact (norm_sub_le_norm_sub_add_norm_sub _ (h N (A i).u) _).trans
    (by linarith only [a,bd])

namespace Context

variable (d : Context G N r ξ)
include d

theorem families (s : Separation r ξ R) (cl : Cluster G.A ξ) (cr : Cluster G.B ξ)
    (hits : ∀ e, ∃ i, S.Hit i (G.x e) (G.y e) ∧ Interior G N ξ R (S.rad N i)) :
    ∃ (H P : ℝ) (u v : E), Comparable G N r H P ∧
      (∀ t, Interior G N ξ R t → H/t ≤ ξ) ∧
      (∀ t, Interior G N ξ R t → |P|/t ≤ ξ) ∧
      Family N G.A u P H r.upper ξ {t | Interior G N ξ R t} ∧
      Family N G.B v P H r.upper ξ {t | Interior G N ξ R t} := by
  obtain ⟨e,_,peak⟩ := exists_max_image G.edges (difference N G) G.exists_edge
  let H := difference N G e
  have max : ∀ f, difference N G f ≤ H := fun f => peak _ (mem_univ f)
  obtain ⟨i,h,w⟩ := hits e
  have mark : Marked G N ξ e i := ⟨h,w.short d.fine.pos⟩
  have pos := d.gap_pos mark
  have tilt := d.rates s w pos max
  have cap := (d.first w e).1
  obtain ⟨u,uu,hu,cu⟩ := cl.choose (G.l e) d.axis.unit d.fine.pos d.fine.tiny w.pt pos cap
    (tilt.1 _)
  obtain ⟨v,uv,hv,cv⟩ := cr.choose (G.m e) d.axis.unit d.fine.pos d.fine.tiny w.pt pos cap
    (tilt.2 _)
  have bd (t) (wt : Interior G N ξ R t) :
      (∀ x, Nearby N u (G.A x) t H ξ) ∧ (∀ y, Nearby N v (G.B y) t H ξ) := by
    have q := d.rates s wt pos max
    have h := wt.short d.fine.pos
    exact ⟨fun x => ⟨uu,(div_le_iff₀ wt.pt).mpr (h.1 x),q.1 x,cu x⟩,
      fun y => ⟨uv,(div_le_iff₀ wt.pt).mpr (h.2 y),q.2 y,cv y⟩⟩
  have comp : Comparable G N r H (top N G e) := by
    refine d.compare mark (bd _ w).2 max ?_
    intro f
    obtain ⟨j,hj,b⟩ := hits f
    exact ⟨j,hj,b.short d.fine.pos⟩
  exact ⟨H,_,u,v,comp,fun _ a => (d.first a e).1,fun _ a => (d.first a e).2,
    ⟨uu,hu,comp.small,fun _ a => (bd _ a).1,G.left_feet⟩,
    ⟨uv,hv,comp.large,fun _ a => (bd _ a).2,G.right_feet⟩⟩

end Context

theorem Comparable.gaps {χ : Option ℕ} {S : Sample E χ} {G : TestGraph S q}
    (p : Comparable G N r H P) (e : G.edge) :
    r.lower ≤ offset N H P (G.A (G.l e))-offset N H P (G.B (G.m e)) := by
  rw [offset,offset,← sub_div,le_div_iff₀ p.pos,sub_sub_sub_cancel_right]
  exact p.lower e

end Voronoi.Exponent.Mixed
