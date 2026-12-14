import Voronoi.Exposure.Trail
import Voronoi.Log.FixedFar

/-!
# The tests of a common slope after a bounded loss of rows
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

def charge (q D d : ℕ) := defects q D + 1 + loss d (cap q)

def Limit {χ : Option ℕ} {S : Sample R3 χ} (G : TestGraph S q) (F : Fin n → S.label → ℝ) (k : ℕ) : Prop :=
  ∀ z : Display (Has G), ∀ V : Finset (Fin n),
    (∀ i ∈ V, z.Bracket (F i) (F i)) → V.card ≤ k

/-- Apply the exact annular estimate just to rows that pass the
current test. All slopes are fixed before the test is chosen. -/
theorem Trail.limit (w : Trail G s O T δ A) (pos : 0 < δ) (le : 2*δ ≤ ε) (small : ε ≤ 1)
    (g : Good Y safe) (r : Room Y s O δ A) (f : Frame R3) (D : ℕ)
    (test : ∀ {b : ℕ} {k : ℝ} {C : Annuli b k}, Annular s (g.move G) O T ε C → Fine C ε →
      Limit (g.move G) (fun i => slope s f O T (C.lo i) ∘ Y.1) (defects q D)) :
    Limit G (fun i => slope s f O T (A.lo i) ∘ Y.1) (charge q D d) := by
  intro z V mid
  by_contra! h
  unfold charge at h
  obtain ⟨t,p,u,a,b⟩ := w.take pos le small g r (m:=defects q D+1) (V:=V) (by omega)
  have f := test b a z Finset.univ (fun i _ => mid _ (u i.succ))
  rw [card_univ,Fintype.card_fin] at f
  omega

theorem Good.label (g : Good Y safe) (G : TestGraph S q) (i : G.I ⊕ G.J) :
    (g.move G).sites i = Y.1 (G.label i) := by cases i <;> rfl

theorem Trail.tight (w : Trail G s O T δ A) (p : 0 < δ) (le : 2*δ ≤ ε)
    (g : Good Y safe) (r : Room Y s O δ A) (pk : 0 < K)
    (test : Tight.CloseTest R3 q D (K+1) γ ε)
    (dir : Transverse f T u v) (margin : 1/K ≤ u) (axis : γ ≤ ‖s.P f.e‖)
    (bound : ∀ i, ‖s.v (S.L (G.label i))‖ ≤ K)
    (align : ∀ i, Aligned f.N (s.A (S.L (G.label i)) O) K δ) :
    Limit G (fun i => slope s f O T (A.lo i) ∘ Y.1) (charge q D d) := by
  refine w.limit p le test.small g r f D ?_
  intro n κ C a b
  refine test.order a b dir w.unit ((one_div_le_one_div_of_le pk (by linarith)).trans margin)
    axis ?_ ?_
  · intro i
    rw [g.label G]
    exact r.size (bound i)
  · intro i
    rw [g.label G]
    obtain ⟨x,u,v⟩ := align i
    have d := pos_of_mul_pos_right (zero_lt_one.trans_le u) pk.le
    exact ⟨x,by linarith only [u,d],(r.res v).trans (by linarith only [le])⟩

/-- Reference position, directions and derivatives on one side,
all measured in the original sample. -/
structure Side (S : Sample R3 (some d)) (s : Scale R3) (O : R3)
    {α : Type} (i : α ↪ S.label) (Q R M : R3) (K δ : ℝ) : Prop where
  depth : 1/K ≤ ‖R‖
  angle : 2/K ≤ |inner ℝ M (Frame.direction R)|
  bound : ∀ a, ‖s.v (S.L (i a))‖ ≤ K
  gradient : ∀ a, ‖s.Q (S.L (i a)) O-Q‖ ≤ δ
  residual : ∀ a, ‖s.A (S.L (i a)) O-R‖ ≤ δ

theorem Side.move {i : α ↪ S.label} (a : Side S s O i Q R T K δ)
    (g : Good Y safe) (r : Room Y s O δ A) (pk : 0 < K) (le : 2*δ ≤ ε) :
    Local.Base s O (Y.1 ∘ i) Q R T (K+1) ε :=
  ⟨(one_div_le_one_div_of_le pk (by linarith)).trans a.depth,
    (div_le_div_of_nonneg_left (by norm_num) pk (by linarith)).trans a.angle,
    fun j => r.size (a.bound j),fun j => (r.grad (a.gradient j)).trans (by linarith only [le]),
    fun j => (r.res (a.residual j)).trans (by linarith only [le]),
    fun _ _ h => g.skew.feet (i.injective.ne h) _⟩

theorem Trail.distant (w : Trail G s O f.T δ A) (p : 0 < δ) (le : 2*δ ≤ ε)
    (g : Good Y safe) (r : Room Y s O δ A) (pk : 0 < K)
    (test : Distant.FarTest R3 q D (K+1) ε)
    (a : Side S s O G.i Q P f.N K δ) (b : Side S s O G.j R U f.N K δ)
    (size : 1/K ≤ ‖Q-R‖) (perp : Q-R = ‖Q-R‖ • f.N) :
    Limit G (fun i => slope s f O f.T (A.lo i) ∘ Y.1) (charge q D d) := by
  refine w.limit p le test.small g r f D ?_
  intro n κ C w fine
  exact test.block w fine (a.move g r pk le) (b.move g r pk le)
    ((one_div_le_one_div_of_le pk (by linarith)).trans size) perp

end
end Voronoi.Exposure
