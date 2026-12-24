import Voronoi.Rising.Bridge

/-!
# The graph test for increasing spatial widths
-/

namespace Voronoi.Rising

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}

open Travel Paths
variable {H₀ ℓ α β γ : ℝ} {w₀ w₁ : Finset S.label → ℝ}
variable {Q₀ : Finset S.label → R3} {B₀ : Stations.Data S.label}
variable {F₀ : Finset (Finset S.label)}

namespace Scale
variable (p : Scale S c ε η J K B₀ w)
include p

theorem pinned (q : ℕ) (test : Stations.AngleTest (χ:=χ) c n f)
    (U : Fin (twice (Stations.needed n)+1) → Finset (Finset S.label))
    (growth : ∀ ⦃r r'⦄, r < r' → ∀ i ∈ U r, ∀ j ∈ U r', gap K*w i ≤ w j)
    (full : ∀ x y, F x y → ∀ r, ∃ i ∈ U r, ∃ z, Pin S (ε/K/100000) s (w i) i x y z) :
    Sparse univ F q (Stations.outer n f (levels S.n)) := by
  by_cases e : ∃ x y, F x y
  case neg => exact Sparse.empty fun x y h => e ⟨x,y,h⟩
  obtain ⟨x,y,h⟩ := e
  have mid (r) : Witness S w ε K s (U r) := by
    obtain ⟨i,u,z,l⟩ := full _ _ h r
    exact ⟨i,u,l.hit.mem,z,l.mem,l.near,l.small⟩
  refine Stations.extract (m:=Stations.span n) (f:=Stations.fee n f) (S:=S) (B:=B₀)
    (ε:=ε) (s:=s) (U ∘ keep) ?_ ?_
  · intro a b l r
    obtain ⟨i,u,z,g⟩ := full _ _ l (keep r)
    refine ⟨i,u,z,g.hit,g.first,g.near,g.off,?_⟩
    exact p.adjust (mid (before r)) g.hit.mem
      (fun _ m => growth (earlier r) _ m _ u) g.mem g.near
  intro o G A u₀ v₀ d col
  refine d.by_steps p.board ?_ test q
  intro r r' lt a b a' b' l l'
  have i := d.pin r l
  have j := d.pin r' l'
  have before' := between (o.strictMono lt)
  have after' := earlier (o r')
  exact p.bridge i.hit.mem j.hit.mem (growth (before'.trans after') _ (col _ l) _ (col _ l'))
    i.mem j.mem i.near j.near i.small (mid (before (o r')))
    (fun _ m => growth before' _ (col _ l) _ m) (fun _ m => growth after' _ m _ (col _ l'))

theorem blocks (V : Motion χ) (q : ℕ) (test : Stations.AngleTest (χ:=χ) c n f)
    (u : Spacing (gap K) (ε/K) M)
    (size : ∀ i ∈ S.M, ∀ x ∈ i, ‖S.Q i x‖ ≤ 201*w i)
    (A₁ : Nearest.Series S w (steps V (twice (Stations.needed n))) M) :
    Sparse univ A₁.record q (price V (Stations.outer n f) (levels S.n)) := by
  have ep : 0 < ε/K/100000 := div_pos (div_pos p.board.setup.pe p.kp) (by norm_num)
  have el : ε/K/100000 ≤ 1 := by
    linarith only [p.shrink,p.board.setup.ec,p.board.setup.cap]
  refine breakup V q ep el u.big u.jump (fun _ m => p.pos m) size
    (fun s i x y z => Pin S (ε/K/100000) s (w i) i x y z) ?_ ?_ A₁
  · intro s i x y z k hit hz h small earlier low
    have r := p.pos earlier.mem
    refine ⟨hit,hz,by linarith only [h,low,r],?_,small⟩
    intro v b
    exact ((S.L v).sizes (S.X k)).1.trans
      (by change ‖S.Q k v‖ ≤ s; linarith only [size _ earlier.mem _ (earlier.mem_of b),low,r])
  intro s U F sub g cover
  exact p.pinned q test U (fun _ _ lt _ a _ b =>
    (mul_le_mul_of_nonneg_right u.high (p.pos (sub _ a)).le).trans (g lt _ a _ b).le) cover

theorem tasks (V : Motion χ) (test : Stations.AngleTest (χ:=χ) c n f)
    (u : Spacing (gap K) (ε/K) M) :
    Tasks S id w (fun _ => True) (levels S.n) (steps V (twice (Stations.needed n)))
      (price V (Stations.outer n f)) M := by
  have gauge : Gauge S id w :=
    ⟨fun _ h => p.pos h,(ordinary S).expand,(ordinary S).along,
      fun _ h _ x _ y => ((ordinary S).spread _ h _ x _ y).trans (p.fit _ h)⟩
  refine ⟨gauge,?_,fun _ _ _ _ _ _ _ _ => represents trivial⟩
  intro i _ x _ I sub fit A
  refine ((p.shift (S.Q i x)).sub sub).blocks V _ test u ?_ A
  intro j hj y hy
  change ‖(S.inUnits (S.Q i x) one_pos).Q j y‖ ≤ _
  rw [Bundle.translated_foot,← dist_eq_norm]
  exact fit _ hj _ hy

end Scale

end
end Voronoi.Rising
