import Voronoi.Log.Vertical
import Voronoi.Log.Common

/-!
# A whole diameter band, using a fixed number of outer and inner samples
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
open Height Nearest Tall Panel Metric Set
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E} {N : E} {q m n D b l u' : ℕ} {G : TestGraph S q}
variable {K M R ξ : ℝ} {a v : Fin (S.k+2)} {F : S.label → S.label → Prop}

namespace Vertical

theorem band (d : Band S N K) (seed : Frame E) (cuts : Tall.Cuts E q m D)
    (prec : Tall.Precision K (1/8) ξ (repeats (defects q D))) (s : Ratios K ξ M R)
    {code : E → Fin b} {c : Fin b × Fin b × Fin b}
    (close : ∀ x y, ‖x‖ ≤ K → ‖y‖ ≤ K → code x = code y → ‖x-y‖ < ξ/2)
    {A : Series S (S.Z N) (repeats m+2) (M*R)} (roles : RoleGraph S F a v)
    (p : Common.Picks A (tag S N code) c F) :
    Count.Sparse univ F u' (Display.cost (repeats m * repeats (defects q D))) := by
  by_cases used : ∃ x y, F x y
  case neg => exact Count.Sparse.empty fun x y g => used ⟨x,y,g⟩
  obtain ⟨x,y,pin⟩ := used
  obtain ⟨i,_,a,ci⟩ := p pin 0
  have pm : 1 ≤ M := by linarith only [s.expand]
  have pr := d.big.trans (s.large d.big)
  obtain ⟨L,U,w⟩ := A.windows pm pr (fun _ hi => d.pos hi)
  let last := Fin.last (repeats m+1)
  obtain ⟨f,hf,low⟩ := exists_min_image (A.part last) (S.Z N) (A.full _)
  let H := S.Z N f
  have ph : 0 < H := d.pos (A.sub _ hf)
  let C := fun G : TestGraph S q => (∀ e, F (G.x e) (G.y e)) ∧ Has G x y
  have tail (G) (g : C G) (e) : ∃ i, S.Hit i (G.x e) (G.y e) ∧ H ≤ S.Z N i := by
    obtain ⟨j,hj,b,_⟩ := p (g.1 e) last
    exact ⟨j,b,low _ hj⟩
  have gaps (k) : Gap (L k) (U k) H K ξ := by
    obtain ⟨x,hx,eq⟩ := w.first k
    exact s.gap d.big ((d.tall x (A.sub _ hx)).trans_eq eq.symm) (w.long k) (w.future k f hf)
  let W := S.W N i
  let Q := axis N (S.X i) (S.L x)
  let T := axis N (S.X i) (S.L y)
  have box {x y : E} (bx : ‖x‖ ≤ K) (by' : ‖y‖ ≤ K) (same : code x = code y) :
      x ∈ closedBall y (ξ/2) := mem_closedBall.mpr (by rw [dist_eq_norm]; exact (close _ _ bx by' same).le)
  let P := fun (G : TestGraph S q) (e : G.edge) => Tall.Hit N G.A G.B (G.l e) (G.m e)
    (closedBall W (ξ/2)) (closedBall Q (ξ/2)) (closedBall T (ξ/2)) K (1/8)
  let Z := fun (k : Fin (repeats m)) (G : TestGraph S q) =>
    ∀ t ∈ Icc (L k) (U k), ∀ e ∈ G.edges, P G e t
  refine Panel.blocks (C:=C) roles pin Z ?_ ?_ (fun G w h => ⟨w,h⟩)
  · intro G g V _bad
    refine Panel.lost w.spans (P:=P G) (cuts.first G _ _ _ _ _ _ _) ?_ V (subset_univ _) _bad
    intro k _ e _
    obtain ⟨j,hj,h,cj⟩ := p (g.1 e) (Series.middle k)
    have eq := cj.trans ci.symm
    obtain ⟨a',ha',big⟩ := tail G g e
    have r := (w.within k _ hj).2
    have gap : 200*K^2*S.Z N j ≤ S.Z N a' :=
      (mul_le_mul s.advance r (d.pos h.mem).le (zero_le_one.trans pr)).trans
        ((w.future _ _ hf).trans big)
    exact ⟨_,w.within k _ hj,_,rfl,
      box (d.center h.mem) (d.center a.mem) (congrArg Prod.fst eq),d.center h.mem,
      ⟨box (d.proj h.mem h.left) (d.proj a.mem a.left) (congrArg (fun u => u.2.1) eq),
        (d.high _ h.mem _ h.left).bound,d.depth h.mem h.left ha'.mem ha'.left gap⟩,
      ⟨box (d.proj h.mem h.right) (d.proj a.mem a.right) (congrArg (fun u => u.2.2) eq),
        (d.high _ h.mem _ h.right).bound,d.depth h.mem h.right ha'.mem ha'.right gap⟩,
      G.wins h⟩
  · intro k
    exact interval prec seed d.unit d.big ph
      (fun G g => (G.last d ph (tail _ g.1)).data d.unit ph) (fun _ g => g.1.2)
      (narrow W ξ) (narrow Q ξ) (narrow T ξ) (gaps k) (fun _ g => g.2) cuts.second


theorem stages [ProperSpace E] (seed : Frame E) (cuts : Tall.Cuts E q m D) (K : ℝ) :
    ∃ B n l, ∀ {S : Sample E} {N : E}, Band S N K →
      ∀ A : Series S (S.Z N) n B, ∀ u, Count.Sparse univ A.record u l := by
  obtain ⟨ξ,px,prec⟩ := Tall.precision K (by norm_num : (0:ℝ) < 1/8) (repeats (defects q D))
  obtain ⟨M,R,r⟩ := Tall.ratios K px
  obtain ⟨b,code,close⟩ := mesh E K (half_pos px)
  let γ := Fin b × Fin b × Fin b
  let size := Fintype.card γ*(repeats m+1)+1
  let cost := 16*(Fintype.card γ^size*Display.cost (repeats m * repeats (defects q D)))
  refine ⟨M*R,size,cost,?_⟩
  intro S N d A u
  have a := Common.coded A (Tall.tag S N code) (F:=fun _ _ => True) (q:=u)
    (n:=repeats m+1) (Nat.lt_succ_self _)
    (fun _ _ _ _ _ roles _ z => band d seed cuts (prec ξ le_rfl) r close roles z)
  exact a.mono (fun _ _ t => ⟨trivial,t⟩)

end Vertical

end Voronoi.Log
