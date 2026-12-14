import Voronoi.Log.Display
import Voronoi.Exponent.PolarCodes

/-!
# The five-edge obstruction from the angular height comparisons
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
namespace Angle

open Exponent.Nearest Polar Angular

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E} {F : S.label → S.label → Prop} {x y : S.label}
variable {p : Parameters E q} {N : E} {a c : Fin b → ℝ}
variable {f : Frame E} {L : S.label → Site E} {r s : Fin (S.k+2)} {u : ℕ}

theorem graph (p : Parameters E q) (I : Intervals p a c) (roles : RoleGraph S F r s)
    (rank : Ranked S F) (same : ∀ i, (S.L i).Same (L i))
    (front : ∀ i, 0 ≤ inner ℝ (L i).u f.e)
    (t : Fin b) (T : Fin p.d.count ↪o Fin b) (earlier : ∀ k, t < T k)
    (first : ∀ ⦃x y⦄, F x y → Observation S f p (a t) (c t) x y)
    (hit : ∀ k, ∀ ⦃x y⦄, F x y → Observation S f p (a (T k)) (c (T k)) x y)
    (order : ∀ k, ∀ ⦃x y⦄, F x y → statistic f L (4*(a (T k)/2)) x ≤
      statistic f L (4*(a (T k)/2)) y) :
    ∀ D : Display F, (∀ k,
      D.Bracket (statistic f L (4*(a (T k)/2))) (statistic f L (4*(a (T k)/2)))) → False := by
  intro D mid
  let V : Finset S.label := {D.a,D.c,D.h,D.b,D.d}
  have small : V.card ≤ 9*q+6 := by
    refine le_trans (b:=5) ?_ (by omega)
    unfold V
    apply (card_insert_le ..).trans
    apply Nat.succ_le_succ
    apply (card_insert_le ..).trans
    apply Nat.succ_le_succ
    apply (card_insert_le ..).trans
    apply Nat.succ_le_succ
    exact card_le_two
  let W := V.filter (Incident F)
  have size : W.card ≤ 9*q+6 := (card_filter_le _ _).trans small
  let left := fun i => S.color i = r
  have forward ⦃x y⦄ (e : edge (either F) left W x y) : F x y :=
    roles.direct e.2.2.1 e.2.2.2
  have ranks (i j k l) (e : edge (either F) left W i j) (g : edge (either F) left W k l) :
      ‖(L i).p‖ ≤ ‖(L l).p‖ := by
    rw [(same i).1,(same l).1]
    exact rank (forward e) (forward g)
  have near (k) (i) (hi : i ∈ W) : Small f (L i) p.ε (4*(a (T k)/2)) := by
    obtain ⟨j,e|e⟩ := (mem_filter.mp hi).2
    · exact two_observations I (earlier k) (first e) (hit k e) (same i) (front i)
    · exact two_observations I (earlier k) (first e).symm (hit k e).symm (same i) (front i)
  have spans := I.spans T
  have choice := spans.chosen (f:=f) p.d size le_rfl L p.tune.pos
    (fun k _ _ e => order k (forward e)) near (fun k _ _ e =>
      (hit k (forward e)).point same fun _ hi => roles.roles (forward e) (mem_filter.mp hi).2)
  obtain ⟨k,ok⟩ := choice
  let Z := statistic f L (4*(a (T k)/2))
  have mem ⦃x y⦄ (e : F x y) (a : x ∈ V) (b : y ∈ V) :
      x ∈ W ∧ y ∈ W :=
    ⟨mem_filter.mpr ⟨a,y,.inl e⟩,mem_filter.mpr ⟨b,x,.inr e⟩⟩
  have lab ⦃x y⦄ (e : F x y) (m : x ∈ W ∧ y ∈ W) :
      Angular.labels (either F) left W Z (Z x) (Z y) :=
    ⟨x,m.1,y,m.2,.inl e,(roles.color e).1,rfl,rfl⟩
  have ab := mem D.ab (by simp [V]) (by simp [V])
  have hb := mem D.hb (by simp [V]) (by simp [V])
  have cd := mem D.cd (by simp [V]) (by simp [V])
  letI : Nonempty S.label := ⟨D.a⟩
  have inj := ok.injective p.tune.pos p.tiny
    (fun _ _ ne => S.skew.different ne (same _) (same _))
  obtain ⟨_,_,_,sel,back⟩ := ok.select roles.simple inj
  obtain ⟨ac,ch,_,bd⟩ := mid k
  rcases (sel.tests p.tune (Chosen.ranks ranks back)).no_inner (lab D.ab ab) (lab D.hb hb) (lab D.cd cd)
      (bd.lt_of_ne (fun e => D.bd (inj ab.2 cd.2 e))) with h|h
  · exact D.ac (inj ab.1 cd.1 (le_antisymm ac h))
  · exact D.ch (inj cd.1 hb.1 (le_antisymm ch h))

def exceptions (d : Decomposition E q) := (9*q+6)^2*(d.numCuts+2)
def layers (d : Decomposition E q) := Middle.layers (exceptions d)

theorem on_layers (p : Parameters E q) (I : Intervals p a c) (roles : RoleGraph S F r s)
    (rank : Ranked S F) (same : ∀ i, (S.L i).Same (L i))
    (front : ∀ i, 0 ≤ inner ℝ (L i).u f.e)
    (t : Fin b) (T : Fin (layers p.d) ↪o Fin b) (earlier : ∀ k, t < T k)
    (first : ∀ ⦃x y⦄, F x y → Observation S f p (a t) (c t) x y)
    (hit : ∀ k, ∀ ⦃x y⦄, F x y → Observation S f p (a (T k)) (c (T k)) x y)
    (order : ∀ k, ∀ ⦃x y⦄, F x y → statistic f L (4*(a (T k)/2)) x ≤
      statistic f L (4*(a (T k)/2)) y) :
    Sparse univ F u (Display.cost (layers p.d)) := by
  let P := fun i => statistic f L (4*(a (T i)/2))
  refine Display.sequence (left:=fun x => S.color x = r) (k:=exceptions p.d)
    P P (fun _ _ g => ⟨(roles.color g).1,fun e =>
      roles.diff (e.symm.trans (roles.color g).2)⟩) le_rfl ?_
  intro D g
  exact graph p I roles rank same front t (g.trans T) (fun k => earlier (g k))
    first (fun k => hit (g k)) (fun k => order (g k)) D

theorem coded (p : Parameters E q) (I : Intervals p a c) (roles : RoleGraph S F r s)
    (rank : Ranked S F) (unit : ‖N‖ = 1) (w : ∀ ⦃x y⦄, F x y → Across S N p.δ a c x y)
    (g : Fin m → Frame E) (h : E → Fin m)
    (near : ∀ T, ‖T‖ = 1 → inner ℝ N T = 0 →
      (g (h T)).N = N ∧ ‖T-(g (h T)).T‖ < p.δ)
    (many : Fintype.card (Fin m × Bool) * layers p.d < b) :
    Sparse univ F u (enough m b * Display.cost (layers p.d)) := by
  have cover := codes_exist p unit w g h near
  refine Sparse.steps (Code S p g a c) many cover ?_
  intro u t
  let H := fun x y => F x y ∧ ∀ k, Code S p g a c u (t k) x y
  have rg : RoleGraph S H r s := roles.sub fun _ _ e => e.1
  have sorted : Ranked S H := fun _ _ _ _ e d => rank e.1 d.1
  exact on_layers p I rg sorted (fun i => same (g u.1) u.2 (S.L i))
    (fun i => forward (g u.1) u.2 (S.L i)) (t 0) (Count.tail t) (first_tail t)
    (fun _ _ e => (e.2 0).1) (fun k _ _ e => (e.2 k.succ).1)
    (fun k _ _ e => (e.2 k.succ).2)

/-- The angular test supplies fixed parameters that work for every
graph bound, even when it is chosen after seeing the number of labels. -/
structure Family (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (χ : Option ℕ := none) where
  δ : ℝ
  pos : 0 < δ
  small : δ ≤ 1
  K : ℝ
  large : 2 ≤ K
  b : ℕ
  l : ℕ
  many : 1 ≤ b
  cover : ∀ (u : ℕ) (S : Sample E χ) (N : E), ‖N‖ = 1 →
    ∀ a c : Fin b → ℝ, (∀ t, 0 < a t) → (∀ t, a t ≤ c t) →
    (∀ ⦃t v⦄, t < v → K*c t ≤ a v) →
    Sparse Finset.univ (Across S N δ a c) u (l*Budget.levels S.n)

def Family.atQ {χ : Option ℕ} (f : Family E χ) (q : ℕ) : Polar.Test E q χ :=
  ⟨f.δ,f.pos,f.small,f.K,f.large,f.b,f.l,f.many,f.cover q⟩

theorem test [ProperSpace E] (seed : Frame E) (d : Decomposition E q) :
    Nonempty (Family E) := by
  obtain ⟨p⟩ := Parameters.exists_of d
  obtain ⟨m,h,w⟩ := frames seed p.pos
  let b := Fintype.card (Fin m × Bool)*layers p.d+1
  refine ⟨p.δ,p.pos,by linarith only [p.small],p.G,p.large,b,16*(enough m b * Display.cost (layers p.d)),Nat.succ_pos _,?_⟩
  intro u S N unit a c pos valid gap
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

end Angle

end Voronoi.Log
