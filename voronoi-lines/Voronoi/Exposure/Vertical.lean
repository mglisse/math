import Voronoi.Exposure.VerticalRoom

/-!
# The vertical case on records with a bounded loss per test
-/

namespace Voronoi.Exposure

open Finset Exponent Exponent.Nearest Set Filter
open scoped Classical Topology
noncomputable section

open Count Log Log.Panel
variable {d q n b m D k : ℕ} {S : Sample R3 (some d)} {G : TestGraph S q}
variable {Y : Layout S} {safe : Safety S} {W V : Finset S.label} {i j : S.label}
variable {δ ξ K H M R : ℝ} {N X O P Q T : R3} {L U : Fin n → ℝ}
open Exponent.Height Exponent.Tall Metric
namespace High
variable {x y : S.label} {B : Series S (S.Z N) (n+2) (M*R)}

variable {a v : Fin (S.k+2)} {F : S.label → S.label → Prop} {u' : ℕ}

theorem band (orig : Band S N K) (seed : Frame R3) (cuts : Tall.Cuts R3 q m D)
    (prec : Tall.Precision (2*K) (1/16) ξ (repeats (defects q D))) (s : Ratios (2*K) ξ M R)
    {code : R3 → Fin b} {c : Fin b × Fin b × Fin b}
    (close : ∀ x y, ‖x‖ ≤ K → ‖y‖ ≤ K → code x = code y → ‖x-y‖ < ξ/2)
    {A : Series S (S.Z N) (repeats (m+loss d (cap q))+2) (M*R)} (roles : RoleGraph S F a v)
    (p : Common.Picks A (tag S N code) c F) :
    Count.Sparse univ F u' (Display.cost (repeats (m+loss d (cap q)) * repeats (defects q D))) := by
  by_cases used : ∃ x y, F x y
  case neg => exact Count.Sparse.empty fun x y g => used ⟨x,y,g⟩
  obtain ⟨x,y,pin⟩ := used
  obtain ⟨i,_,a,ci⟩ := p pin 0
  have pm : 1 ≤ M := by linarith only [s.expand]
  have big : 1 ≤ 2*K := by linarith only [orig.big]
  have two : 2 ≤ R := le_trans (by linarith only [orig.big] : 2 ≤ 2*K) (s.large big)
  have pr : 1 ≤ R := by linarith only [two]
  obtain ⟨L,U,w⟩ := A.windows pm pr (fun _ hi => orig.pos hi)
  let last := Fin.last (repeats (m+loss d (cap q))+1)
  obtain ⟨f,hf,low⟩ := exists_min_image (A.part last) (S.Z N) (A.full _)
  let H := S.Z N f
  have ph : 0 < H := orig.pos (A.sub _ hf)
  let C := fun G : TestGraph S q => (∀ e, F (G.x e) (G.y e)) ∧ Has G x y
  have tail (G) (g : C G) (e) : ∃ i, S.Hit i (G.x e) (G.y e) ∧ H ≤ S.Z N i := by
    obtain ⟨j,hj,b,_⟩ := p (g.1 e) last
    exact ⟨j,b,low _ hj⟩
  have gaps (k) : Gap (L k) (U k) H (2*K) ξ := by
    obtain ⟨a,ha⟩ := A.full 0
    exact s.gap big ((mul_le_mul two (orig.tall a (A.sub _ ha))
      (by linarith only [big]) (zero_le_one.trans pr)).trans (w.past k a ha))
      (w.long k) (w.future k f hf)
  let W := S.W N i
  let Q := axis N (S.X i) (S.L x)
  let T := axis N (S.X i) (S.L y)
  have box {x y : R3} (u : ‖x‖ ≤ K) (v : ‖y‖ ≤ K) (eq : code x = code y) : dist x y < ξ/2 :=
    by rw [dist_eq_norm]; exact close _ _ u v eq
  obtain ⟨δ,wid⟩ := Outer.margin w.apart
  obtain ⟨Y,r,mv⟩ := realize (prepare orig ph wid.pos L U W Q T ξ)
  let P := fun (G : TestGraph S q) (e : G.edge) => Tall.Hit N (mv.move G).A (mv.move G).B
    (G.l e) (G.m e) (closedBall W (ξ/2)) (closedBall Q (ξ/2)) (closedBall T (ξ/2)) (2*K) (1/16)
  let Z := fun (k : Fin (repeats (m+loss d (cap q)))) (G : TestGraph S q) =>
    ∀ t ∈ Icc (L k) (U k), ∀ e ∈ G.edges, P G e t
  refine Panel.blocks (C:=C) roles pin Z ?_ ?_ (fun G w h => ⟨w,h⟩)
  · intro G g V bad
    refine wid.blocks G (S.Z N) (P:=P G) (cuts.first (mv.move G) _ _ _ _ _ _ _) ?_ V bad
    intro k clear e
    obtain ⟨j,hj,h,cj⟩ := p (g.1 e) (Series.middle k)
    have eq := cj.trans ci.symm
    obtain ⟨a',ha',late⟩ := tail G g e
    have inspan := w.within k _ hj
    have adv : 200*K^2 ≤ R := by linarith only [s.advance,sq_nonneg K]
    have gap : 200*K^2*S.Z N j ≤ S.Z N a' :=
      (mul_le_mul adv inspan.2 (orig.pos h.mem).le (zero_le_one.trans pr)).trans
        ((w.future _ _ hf).trans late)
    have ready := on_edge G e clear inspan h
    have z := r.2 j _ _ (labels G) k h inspan
      (box (orig.center h.mem) (orig.center a.mem) (congrArg Prod.fst eq))
      (box (orig.proj h.mem h.left) (orig.proj a.mem a.left) (congrArg (fun u => u.2.1) eq))
      (box (orig.proj h.mem h.right) (orig.proj a.mem a.right) (congrArg (fun u => u.2.2) eq))
      (orig.depth h.mem h.left ha'.mem ha'.left gap) (orig.depth h.mem h.right ha'.mem ha'.right gap)
    exact ⟨_,z.height,_,rfl,z.center,z.bound,z.left,z.right,mv.win (e:=e) ready⟩
  · intro k
    refine mv.panel (Vertical.interval (x:=x) (y:=y) prec seed orig.unit big ph ?_ ?_
      (narrow W ξ) (narrow Q ξ) (narrow T ξ) (gaps k) ?_ cuts.second)
    · rintro _ ⟨G,⟨g,_⟩,rfl⟩
      exact moved orig ph mv r (G:=G) (tail _ g)
    · rintro _ ⟨G,⟨g,_⟩,rfl⟩
      exact g.2
    · rintro _ ⟨G,⟨_,h⟩,rfl⟩
      exact h

theorem stages (d : ℕ) (seed : Frame R3) (cuts : Tall.Cuts R3 q m D) (K : ℝ) :
    ∃ B n l, ∀ {S : Sample R3 (some d)} {N : R3}, Band S N K →
      ∀ A : Series S (S.Z N) n B, ∀ u, Count.Sparse univ A.record u l := by
  obtain ⟨ξ,px,prec⟩ := Tall.precision (2*K) (by norm_num : (0:ℝ) < 1/16) (repeats (defects q D))
  obtain ⟨M,R,r⟩ := Tall.ratios (2*K) px
  obtain ⟨b,code,close⟩ := mesh R3 K (half_pos px)
  let γ := Fin b × Fin b × Fin b
  let size := Fintype.card γ*(repeats (m+loss d (cap q))+1)+1
  let cost := 16*(Fintype.card γ^size*Display.cost (repeats (m+loss d (cap q)) * repeats (defects q D)))
  refine ⟨M*R,size,cost,?_⟩
  intro S N orig A u
  have a := Common.coded A (Tall.tag S N code) (F:=fun _ _ => True) (q:=u)
    (n:=repeats (m+loss d (cap q))+1) (Nat.lt_succ_self _)
    (fun _ _ _ _ _ roles _ z => band orig seed cuts (prec ξ le_rfl) r close roles z)
  exact a.mono (fun _ _ t => ⟨trivial,t⟩)

end High

end
end Voronoi.Exposure
