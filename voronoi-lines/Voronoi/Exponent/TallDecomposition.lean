import Voronoi.Exponent.TwoLists

/-!
# The annular and large height decompositions
-/

namespace Voronoi.RealAlgebra.Context

open Exponent Set Finset
open scoped Classical

variable {A W R : Type*} [CommRing R] {D : Context A W R}
variable {X Y : A → W → R3} {f g : A → W → ℝ} {F G : A → W → Prop}
variable {n m q l : ℕ}

open Nearest Local Metric Height

theorem limit {S : Sample R3} (G : TestGraph S q) :
    (univ : Finset (G.I ⊕ G.J)).card ≤ 9*q+6+(9*q+6) := by
  rw [card_univ,Fintype.card_sum]; exact Nat.add_le_add G.capL G.capR

theorem annular (q : ℕ) : ∃ D, AnnularCuts R3 q D := by
  obtain ⟨m,close⟩ := all_choices (9*q+6+(9*q+6))
  obtain ⟨n,sep⟩ := separated q
  refine ⟨max m n,?_,?_⟩
  · intro S G s f O T ξ b κ Z
    obtain ⟨C,c,h⟩ := close _ (limit G) s f O T (Sum.elim G.A G.B) ξ
    exact ⟨C,c.trans (le_max_left _ _),fun k _ z i hi j hj _ => h i hi j hj z⟩
  · intro S G s g O η
    obtain ⟨C,c,h⟩ := sep G s G.A G.B g O η
    exact ⟨C,c.trans (le_max_right _ _),h⟩

theorem vector.closed_ball (p : D.vector X) (O : A → R3) (ξ : A → ℝ) :
    D.formula (fun a w => X a w ∈ closedBall (O a) (ξ a)) := by
  simpa only [Metric.mem_closedBall,dist_eq_norm] using
    (p.sub (D.vector_const O)).norm_le (D.scalar_const ξ)

theorem vector.contact (p : D.vector X) (N Q : A → R3) (L : A → Site R3) (ξ K c : A → ℝ) :
    D.formula (fun a w =>
      Tall.Contact (N a) (X a w) (L a) (closedBall (Q a) (ξ a)) (K a) (c a)) := by
  have axis := (p.foot L).horizontal N
  refine ((axis.closed_ball Q ξ).and (((p.foot L).norm_le (D.scalar_const K)).and
    (((p.horizontal N).sub axis).le_norm (D.scalar_const c)))).congr ?_
  exact fun _ _ => ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.mem,h.foot,h.depth⟩⟩

structure High (n : ℕ) extends Sides n where
  N : R3
  W : R3
  Q : R3
  T : R3
  K : ℝ
  c : ℝ
  ξ : ℝ

def High.has (a : High n) (t : ℝ) :=
  Tall.Hit a.N a.A a.B a.i a.j (closedBall a.W a.ξ) (closedBall a.Q a.ξ)
    (closedBall a.T a.ξ) a.K a.c t

theorem high_formula (n : ℕ) : (line (High n)).formula High.has := by
  unfold High.has Tall.Hit
  apply exists_space
  let D := line (High n)
  have x := D.last_space
  refine ((x.z (fun a => a.N)).eq (scalar_line _).lift.lift.lift).and ?_
  have w := x.horizontal (fun a => a.N)
  have l := x.contact High.N High.Q (fun a => a.A a.i) High.ξ High.K High.c
  have r := x.contact High.N High.T (fun a => a.B a.j) High.ξ High.K High.c
  refine ((w.closed_ball High.W High.ξ).and ((w.norm_le (D.next.next.next.scalar_const High.K)).and
    (l.and (r.and (x.sides (fun a => a.toSides)))))).congr ?_
  exact fun _ _ => ⟨fun ⟨g,f,h,z,v⟩ => ⟨g,f,h,z,v⟩,
    fun h => ⟨h.center,h.bound,h.left,h.right,h.win⟩⟩

theorem high (q : ℕ) : ∃ m D, Tall.Cuts R3 q m D := by
  obtain ⟨l,close⟩ := all_choices (9*q+6+(9*q+6))
  obtain ⟨n,sep⟩ := separated q
  obtain ⟨m,h⟩ := few (high_formula (9*q+6)) q
  refine ⟨m,max l n,?_,?_⟩
  · intro S G N W Q T K c ξ
    exact h G fun e => ⟨Sides.ofEdge G G.A G.B e,N,W,Q,T,K,c,ξ⟩
  · intro S G u
    refine ⟨?_,sep.at_scale _ _ _ _ (le_max_right _ _)⟩
    intro f O T r a v ξ
    obtain ⟨C,c,g⟩ := close _ (limit G) u.s f O T
      (Sum.elim (u.site ∘ G.A) (u.site ∘ G.B)) ξ
    exact ⟨C,c.trans (le_max_left _ _),fun k _ z i hi j hj _ => g i hi j hj z⟩

end Voronoi.RealAlgebra.Context
