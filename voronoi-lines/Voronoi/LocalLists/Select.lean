import Voronoi.LocalLists.Minima

/-!
# The common list for one connected test
-/

namespace Voronoi.LocalLists

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n}
variable {F W : Finset Z} {t : Fin b ↪o Fin n} {δ τ σ R : ℝ} {a₁ a₂ : Bool}

theorem common (q : Valid T V F L (2^k)) (l : ShortCore.Long T F k) (p : Small V F)
    (tiny : 1 ≤ η*2^k) (z : Spaced t i j) :
    ∃ A : Annuli b (2^k), Fits (T.pick t) V F η A := by
  obtain ⟨x,y,u,v,r,s,g⟩ := extrema T.t p.used
  have start (a : Fin b) :=
    walk_gap q (p.near _ (s i) _ (r (t a))) (z.start a) (v i) (u (t a))
  have earlier ⦃a c : Fin b⦄ (h : a < c) :=
    walk_gap q (p.near _ (s (t a)) _ (r (t c))) (z.middle h) (v (t a)) (u (t c))
  let A : Annuli b (2^k) := {
    core := T.t (y i) i (v i)
    lo a := T.t (x (t a)) (t a) (u (t a))
    hi a := T.t (y (t a)) (t a) (v (t a))
    core_pos := q.pos _ (s i) _ _
    lo_pos a := q.pos _ (r (t a)) _ _
    valid a := (g _ (r (t a)) (t a) (u (t a))).2
    near := start
    gaps := earlier }
  refine ⟨A,?_,fun _ m a => g _ m (t a),
    fun a => err A.core_pos.le tiny (by positivity) (A.near a),?_⟩
  · intro a e m w h eq
    exact (le_mul_of_one_le_left dist_nonneg q.large).trans
      ((q.adjacent a _ m _ h eq i false).trans (g _ m i false).2)
  intro w h a
  exact walk_far q l (p.near _ (s (t a)) _ h) (z.finish a) (v (t a)) tiny

end
end Voronoi.LocalLists
