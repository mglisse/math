import Voronoi.Exponent.PolarGraph
import Voronoi.Exponent.Codes

/-!
# The angular test on actual marks, including both finite codes

There is no need to know the small graph when choosing an order
sign. The finite code includes that sign for each possible central
slope, with the frame fixed by the direction code of that step.
-/

namespace Voronoi.Exponent.Nearest.Polar

open Finset Count Angular
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {q b m : ℕ} {S : Sample E} {F : S.label → S.label → Prop}
variable {p : Parameters E q} {N : E} {a c : Fin b → ℝ} {r s : Fin (S.k+2)}

def Code (S : Sample E) (p : Parameters E q) (g : Fin m → Frame E)
    (a c : Fin b → ℝ) (u : Fin m × Bool) (t : Fin b) (x y : S.label) :=
  Observation S (axes (g u.1) u.2) p (a t) (c t) x y ∧
  statistic (axes (g u.1) u.2) (orient (g u.1) u.2 ∘ S.L) (4*(a t/2)) x ≤
    statistic (axes (g u.1) u.2) (orient (g u.1) u.2 ∘ S.L) (4*(a t/2)) y

def enough (m b : ℕ) := (Fintype.card (Fin m × Bool))^b

theorem codes_exist (p : Parameters E q) (unit : ‖N‖ = 1)
    (w : ∀ ⦃x y⦄, F x y → Across S N p.δ a c x y)
    (g : Fin m → Frame E) (h : E → Fin m)
    (near : ∀ T, ‖T‖ = 1 → inner ℝ N T = 0 →
      (g (h T)).N = N ∧ ‖T-(g (h T)).T‖ < p.δ)
    (x y) (e : F x y) (t) : ∃ u, Code S p g a c u t x y := by
  obtain ⟨i,z,bound⟩ := w e t
  let j := h (ray N (S.X i))
  obtain ⟨n,d⟩ := near _ z.unit (perpendicular unit _)
  obtain ⟨v,ord⟩ := order_code (g j) S.L x y (4*(a t/2))
  refine ⟨(j,v),?_,ord⟩
  change Observation S (axes (g j) v) p (a t) (c t) x y
  unfold Observation
  rw [axes_N,axes_T,show (g j).N = N from n]
  exact ⟨i,z,bound,d⟩

theorem coded (p : Parameters E q) (I : Intervals p a c) (roles : RoleGraph S F r s)
    (rank : Ranked S F) (unit : ‖N‖ = 1) (w : ∀ ⦃x y⦄, F x y → Across S N p.δ a c x y)
    (g : Fin m → Frame E) (h : E → Fin m)
    (near : ∀ T, ‖T‖ = 1 → inner ℝ N T = 0 →
      (g (h T)).N = N ∧ ‖T-(g (h T)).T‖ < p.δ)
    (many : Fintype.card (Fin m × Bool) * p.d.count < b) :
    Sparse univ F q (enough m b) := by
  have cover := codes_exist p unit w g h near
  suffices Sparse univ F q (Fintype.card (Fin m × Bool)^b*1) by
    rwa [mul_one] at this
  refine Sparse.steps (Code S p g a c) many cover ?_
  intro u t
  let H := fun x y => F x y ∧ ∀ k, Code S p g a c u (t k) x y
  have rg : RoleGraph S H r s := roles.sub fun _ _ e => e.1
  have sorted : Ranked S H := fun _ _ _ _ e d => rank e.1 d.1
  exact graph p I rg sorted (fun i => same (g u.1) u.2 (S.L i))
    (fun i => forward (g u.1) u.2 (S.L i)) (t 0) (Count.tail t) (first_tail t)
    (fun _ _ e => (e.2 0).1) (fun k _ _ e => (e.2 k.succ).1)
    (fun k _ _ e => (e.2 k.succ).2)

theorem by_rank (f : S.label → ℝ)
    (diff : ∀ ⦃x y⦄, F x y → S.color x ≠ S.color y)
    (test : ∀ (T : S.label → S.label → Prop) (r s : Fin (S.k+2)), RoleGraph S T r s →
      (∀ ⦃x y⦄, T x y → either F x y) →
      (∀ ⦃i j k l⦄, T i j → T k l → f i ≤ f l) → Sparse univ T q m) :
    Sparse univ F q (16*m*Budget.levels S.n) := by
  rw [mul_comm]
  refine Sparse.rank f S.rank_size
    (fun x y e => ⟨mem_univ _,mem_univ _,fun a => diff e (congrArg S.color a)⟩) ?_
  intro G left sub sides sorted
  let H := fun x y => either G x y ∧ left x
  have inc ⦃x y⦄ (e : H x y) : either F x y :=
    e.1.imp (fun g => sub g) fun g => sub g
  have opp ⦃x y⦄ (e : H x y) : ¬ left y :=
    e.1.elim (fun a => (sides a).mp e.2)
      (fun a h => (sides a).mp h e.2)
  have different ⦃x y⦄ (e : H x y) : S.color x ≠ S.color y :=
    (inc e).elim (fun a => diff a) fun a => (diff a).symm
  have dirs : Sparse univ H q (16*m) := by
    refine Sample.by_roles different ?_
    intro r s ne
    refine test (S.RolesAt r s H) r s ⟨ne,fun _ _ e => ⟨e.1,e.2.1⟩⟩
      (fun _ _ e => inc e.2.2) ?_
    intro i j k l a d
    exact sorted a.2.2.1 d.2.2.1.symm a.2.2.2 (opp d.2.2)
  refine dirs.reorder ?_
  intro x y g
  by_cases e : left x
  · exact .inl ⟨.inl g,e⟩
  · have ly := (sides g).not.mp e
    exact .inr ⟨.inr g,not_not.mp ly⟩

theorem test [ProperSpace E] (seed : Frame E) (d : Decomposition E q) :
    Nonempty (Test E q) := by
  obtain ⟨p⟩ := Parameters.exists_of d
  obtain ⟨m,h,w⟩ := frames seed p.pos
  let b := Fintype.card (Fin m × Bool)*p.d.count+1
  refine ⟨p.δ,p.pos,by linarith only [p.small],p.G,p.large,b,16*enough m b,Nat.succ_pos _,?_⟩
  intro S N unit a c pos valid gap
  let A := Across S N p.δ a c
  by_cases some : ∃ x y, A x y
  case neg => exact Sparse.empty fun x y e => some ⟨x,y,e⟩
  obtain ⟨i,j,e⟩ := some
  have I : Intervals p a c := by
    refine ⟨pos,valid,?_,gap⟩
    intro t
    obtain ⟨_,u,v⟩ := e t
    exact v.1.trans u.cap
  have diff ⦃x y⦄ (e : A x y) : S.color x ≠ S.color y := by
    obtain ⟨_,u,_⟩ := e ⟨0,Nat.succ_pos _⟩
    exact u.hit.ne_color
  obtain ⟨g,near⟩ := w N unit
  refine by_rank (S:=S) (fun x => ‖(S.L x).p‖) diff ?_
  intro T r s roles inc sorted
  refine coded p I roles sorted unit ?_ g h near (Nat.lt_succ_self _)
  intro x y z t
  rcases inc z with v|v
  · exact v t
  · obtain ⟨i,u,v⟩ := v t
    exact ⟨i,u.symm,v⟩

end Voronoi.Exponent.Nearest.Polar
