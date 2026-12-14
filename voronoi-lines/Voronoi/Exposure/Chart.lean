import Voronoi.Exposure.Slopes
import Voronoi.Log.ChartRule

/-!
# One common reference frame from the unperturbed marks
-/

namespace Voronoi.Exposure

open Finset Exponent Exponent.Nearest Set Filter
open scoped Classical Topology
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

open Count

variable {S : Sample R3 (some d)} {W T U V : Finset S.label} {i j k l : S.label}
variable {Y : Layout S} {h : S.Hit W i j}
variable {q : ℕ} {safe : Safety S} {G : TestGraph S q} {e : G.edge}

open Local
variable {κ ε δ : ℝ} {O T P U X : R3} {A : Annuli n κ} {s : Scale R3}

open Log
variable {K γ J μ ξ u v : ℝ} {D : ℕ} {f : Frame R3} {Q R B : R3}
variable {i j : Finset S.label} {x y : S.label}
namespace Chart

open Log.Chart (View)

theorem common_plane (w : Observations G s i T B K μ A) (pn : 0 < n) (acc : Precision K J ε μ)
    (hx : x ∈ i) (hy : y ∈ i) (m : Margin K γ J)
    (size : γ ≤ ‖s.P (S.grad s i x-S.grad s i y)‖) :
    ∃ U, ‖U‖ = 1 ∧ inner ℝ (S.grad s i x-S.grad s i y) U = 0 ∧
      ∀ G' : TestGraph S q, Observations G' s i T B K μ A → Trail G' s (S.Y s i) U ε A := by
  obtain ⟨U,unit,orth,close⟩ := w.plane pn acc hx hy m size
  refine ⟨U,unit,orth,?_⟩
  intro G' v
  refine ⟨unit,v.fine.mono acc.pos acc.cap,?_⟩
  intro k e
  obtain ⟨W,a,_,t,u,l⟩ := v.outer k e
  exact ⟨W,a,t,u,l.adjust ((A.lo_pos _).trans_le u.1) close acc.tilt⟩

theorem separated (seed : Frame R3) (hit : S.Hit i x y) (pn : 0 < n)
    (test : Distant.FarTest R3 q D (J+1) ε) (acc : Precision K J (ε/2) μ)
    (m : Margin K γ J) (size : γ ≤ ‖s.P (S.grad s i x-S.grad s i y)‖) :
    Panel (View (q:=q) s i x y T B K μ A) (Fin n) (charge q D d) := by
  refine Panel.nonempty ?_
  rintro G ⟨w,_⟩
  obtain ⟨U,unit,orth,ann⟩ := common_plane w pn acc hit.left hit.right m size
  have large := one_div_le_one_div_of_le w.bounds.pos m.big
  have rs := m.sep.trans (size.trans (s.contract _))
  have pf := (one_div_pos.mpr (w.bounds.pos.trans_le m.big)).trans_le rs
  have p : inner ℝ (Frame.direction (S.grad s i x-S.grad s i y)) U = 0 := by
    rw [Frame.direction,real_inner_smul_left,orth,mul_zero]
  obtain ⟨g,gn,gt,_⟩ := seed.with_axes (Frame.dir_unit pf) unit p 0
  subst U
  have pos := half_pos test.pos
  obtain ⟨Y,r,good⟩ := realize (room S s (S.Y s i) pos A)
  refine ⟨fun k => slope s g (S.Y s i) g.T (A.lo k) ∘ Y.1,
    fun k => slope s g (S.Y s i) g.T (A.lo k) ∘ Y.1,?_⟩
  rintro G ⟨w,e,rfl,rfl⟩
  have a := w.left hit acc
  have b := w.right hit acc
  exact (ann _ w).distant pos (by linarith) good r (w.bounds.pos.trans_le m.big) test
    ⟨large.trans (w.bounds.low _ hit.left),by rw [gn]; exact w.bounds.angle hit.left hit.right m size,
     fun j => (a j).1.trans m.big,fun j => (a j).2.1,fun j => (a j).2.2⟩
    ⟨large.trans (w.bounds.low _ hit.right),by rw [gn]; exact w.bounds.angle_right hit.left hit.right m size,
     fun j => (b j).1.trans m.big,fun j => (b j).2.1,fun j => (b j).2.2⟩
    rs (by rw [gn,← Frame.dir_eq pf])

theorem close (seed : Frame R3) (hit : S.Hit i x y) (pn : 0 < n)
    (test : Tight.CloseTest R3 q D (J+1) (1/(2*K^2)) ε) (acc : Precision K J (ε/4) μ)
    (m : Margin K (1/K) J) (size : ‖s.P (S.grad s i x-S.grad s i y)‖ ≤ ε/4) :
    Panel (View (q:=q) s i x y T B K μ A) (Fin n) (charge q D d) := by
  refine Panel.nonempty ?_
  rintro G ⟨w,_⟩
  obtain ⟨z,hy,far⟩ := w.bounds.far _ hit.left
  obtain ⟨U,unit,orth,ann⟩ := common_plane w pn acc hit.left hy m far
  have pj := w.bounds.pos.trans_le m.big
  have pm := (one_div_pos.mpr pj).trans_le (m.sep.trans (far.trans (s.contract _)))
  have pr := w.bounds.res_pos hit.left
  have a := w.bounds.angle hit.left hy m far
  rw [real_inner_comm] at a
  have perp : inner ℝ U (Frame.direction (S.grad s i x-S.grad s i z)) = 0 := by
    rw [Frame.direction,real_inner_smul_right,real_inner_comm,orth,mul_zero]
  obtain ⟨f,u,b,eq,_,dir,angle⟩ := seed.separated_axes (Frame.dir_unit pr) unit perp
    (lt_of_lt_of_le (by positivity) a) 0
  rw [Frame.dir_unit pm,mul_one] at angle
  have pos := half_pos test.pos
  have pq : 0 < ε/4 := by linarith only [pos]
  have le : ε/4 ≤ ε/2 := by linarith only [pos]
  obtain ⟨Y,r,good⟩ := realize (room S s (S.Y s i) pos A)
  refine ⟨fun k => slope s f (S.Y s i) U (A.lo k) ∘ Y.1,
    fun k => slope s f (S.Y s i) U (A.lo k) ∘ Y.1,?_⟩
  rintro G ⟨w,e,rfl,rfl⟩
  refine ((ann _ w).grow pq le).tight pos (by linarith) good r pj test dir
    (by rw [div_eq_mul_inv] at a ⊢; linarith only [a,angle]) (w.bounds.transverse hit.left f.norme (eq ▸ f.eN)) ?_ ?_
  · rintro (j|j)
    · exact (w.left hit acc j).1.trans m.big
    · exact (w.right hit acc j).1.trans m.big
  · intro j
    refine ⟨‖S.res s i (G.x e)‖,?_,?_⟩
    · rw [mul_comm]
      exact (div_le_iff₀ pj).mp (m.sep.trans (w.bounds.low _ hit.left))
    rw [eq,← Frame.dir_eq pr]
    cases j with
    | inl z => exact (w.left hit acc z).2.2.trans le
    | inr z =>
      have d := (res_change _ _ _ _ _).trans size
      rw [norm_sub_rev] at d
      exact (norm_sub_le_norm_sub_add_norm_sub _ (S.res s i (G.y e)) _).trans
        ((add_le_add (w.right hit acc z).2.2 d).trans (by linarith))
end Chart

end
end Voronoi.Exposure
