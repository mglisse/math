import Voronoi.Rate.Winners

/-!
# Polynomial bounds for the lifted and local tests
-/

namespace Voronoi.Rate

open RealAlgebra Polynomial Finset Filter Set
open scoped Classical Topology

variable {I J R S : Type*} [CommRing R] [CommRing S]
variable {A B : Type 1} {W : Type} [TopologicalSpace W]
variable {n m k : ℕ} {a b c d t x y z : ℝ}

open Context Exponent Exponent.Nearest

variable {q l : ℕ}

abbrev width (q : ℕ) := 9*q+6+(9*q+6)

theorem lifted_cost : ∃ k : ℕ, ∀ q : ℕ, LiftedSlice.Uniform R3 q ((9*q+6+2)^k) := by
  let G := Σ n, Signed n
  let P (a : G) := LiftedSlice.Win a.2.L a.2.V a.2.b a.2.i a.2.j
  have f : Tower.axis.next.next.uniform Sigma.fst (fun a : G => fun w => P a (xyz w)) :=
    Tower.axis.next.next.signed (xyz_poly G) (ι:=fun a => a.2.ι)
      (fun a => a.2.V) (fun a => a.2.small) (fun a => a.2.i) (fun a => a.2.j)
      (fun a => a.2.L) (fun a => a.2.b)
  obtain ⟨k,g⟩ := Tower.uniform.space_bound (P:=P) f
  refine ⟨k,fun q => ⟨one_le_pow₀ (by omega),?_⟩⟩
  intro ι L _ V small b
  have pair (i j : ι) := g ⟨_,⟨⟨ι,V,small,L,i,j⟩,b⟩⟩
  choose t h using pair
  exact ⟨t,fun i _ j _ x y hx _ eq => h i j x y hx eq⟩

abbrev NearData := Σ n, Close n
abbrev NearData.pred (a : NearData) :=
  Local.Hit a.2.s a.2.f a.2.O a.2.T a.2.L a.2.V a.2.i a.2.j a.2.ξ

theorem near_formula :
    Tower.axis.next.uniform Sigma.fst (fun a : NearData => fun w => a.pred w.1 w.2) := by
  let D := line NearData
  have t := (scalar_line NearData).lift
  have y := D.last
  have bound := (D.next.scalar_const (fun a => a.2.ξ)).mul t
  refine (Tower.axis.next.basic _ (y.abs_le bound)).and ?_
  apply Tower.uniform.exists_real (D:=Tower.axis.next)
    (F:=fun (a : NearData) w => |w.2| ≤ a.2.ξ * w.1.1 ∧
      Local.PairWin a.2.s a.2.L a.2.V a.2.i a.2.j
        (a.2.O + Local.disp a.2.f a.2.T w.1.1 w.1.2 w.2))
  refine (Tower.axis.next.next.basic _ (D.next.last.abs_le bound.lift)).and ?_
  have X : D.next.next.vector (fun a w =>
      a.2.O + Local.disp a.2.f a.2.T w.1.1 w.1.2 w.2) :=
    (D.next.next.vector_const (fun a => a.2.O)).add
      ((((D.next.next.vector_const (fun a => a.2.T)).smul t.lift).add
      ((D.next.next.vector_const (fun a => a.2.f.N)).smul y.lift)).add
      ((D.next.next.vector_const (fun a => a.2.f.e)).smul D.next.last))
  exact Tower.axis.next.next.pair X (ι:=fun a => a.2.ι)
    (fun a => a.2.s) (fun a => a.2.V) (fun a => a.2.small)
    (fun a => a.2.i) (fun a => a.2.j) (fun a => a.2.L)

theorem near_all : ∃ k : ℕ, ∀ (n : ℕ) {ι : Type} (V : Finset ι), V.card ≤ n →
    ∀ (s : Scale R3) (f : Frame R3) (O T : R3) (L : ι → Site R3) (ξ : ℝ),
    ∃ C : Finset ℝ, C.card ≤ n*n*(n+2)^k ∧
      ∀ i ∈ V, ∀ j ∈ V, ChoiceOff (Local.Hit s f O T L V i j ξ) C := by
  obtain ⟨k,h⟩ := Tower.uniform.choice (F:=NearData.pred) near_formula
  refine ⟨k,?_⟩
  intro n ι V size s f O T L ξ
  have prod : (V ×ˢ V).card ≤ n*n := by rw [card_product]; exact Nat.mul_le_mul size size
  obtain ⟨C,c,w⟩ := simultaneous (V ×ˢ V) (fun x => ChoiceOff (Local.Hit s f O T L V x.1 x.2 ξ))
    (m:=(n+2)^k) prod (fun x => h ⟨n,⟨⟨ι,V,size,L,x.1,x.2⟩,s,f,O,T,ξ⟩⟩)
    (fun _ _ _ sub g _ _ free => g (fun t ht mem => free t ht (sub mem)))
  exact ⟨C,c,fun i hi j hj => w (i,j) (Finset.mem_product.mpr ⟨hi,hj⟩)⟩

abbrev SliceData := Σ n, Sliced n

theorem slice_formula :
    Tower.axis.uniform Sigma.fst (fun a : SliceData => a.2.has) := by
  unfold Sliced.has
  apply Tower.uniform.exists_space
  have x := (line SliceData).last_space
  refine (Tower.axis.next.next.next.basic _ (x.slice (fun a => a.2.g) (fun a => a.2.O)
    (fun a => a.2.η) (scalar_line _).lift.lift.lift)).and ?_
  exact Tower.axis.next.next.next.both x (ι:=fun a => a.2.I) (β:=fun a => a.2.J)
    (fun a => a.2.capL) (fun a => a.2.capR) (fun a => a.2.i) (fun a => a.2.j)
    (fun a => a.2.A) (fun a => a.2.B) (fun a => a.2.s)

theorem slice_cost :
    ∃ k : ℕ, ∀ q, SeparatedCuts q ((9*q+6)^2*(9*q+6+2)^k) := by
  obtain ⟨k,h⟩ := slice_formula.cuts
  refine ⟨k,?_⟩
  intro q S G s A B g O η
  let f : G.edge → SliceData := fun e => ⟨_,⟨Sides.ofEdge G A B e,s,g,O,η⟩⟩
  have cap : G.edges.card ≤ (9*q+6)^2 := by rw [TestGraph.edges,card_univ]; exact G.few
  obtain ⟨C,c,u⟩ := simultaneous G.edges (fun i => ConstantOff (f i).2.has)
    (m:=(9*q+6+2)^k) cap (fun i => h (f i))
    (fun _ _ _ sub g _ _ free => g (fun t ht mem => free t ht (sub mem)))
  exact ⟨C,c,fun _ _ clear i hi x hx g₁ y hy => u i hi clear x hx y hy g₁⟩

theorem annular_cost : ∃ k : ℕ, ∀ q, Local.AnnularCuts R3 q ((width q+2)^k) := by
  obtain ⟨k,close⟩ := near_all
  obtain ⟨l,sep⟩ := slice_cost
  refine ⟨2+(k+l),fun q => ⟨?_,?_⟩⟩
  · intro S G s f O T ξ b κ Z
    obtain ⟨C,c,h⟩ := close (width q) _ (limit G) s f O T (Sum.elim G.A G.B) ξ
    refine ⟨C,c.trans ?_,fun k _ z i hi j hj _ => h i hi j hj z⟩
    rw [pow_add,sq]
    gcongr <;> omega
  · intro S G s g O η
    obtain ⟨C,c,h⟩ := sep q G s G.A G.B g O η
    refine ⟨C,c.trans ?_,h⟩
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by unfold width; omega) _)
      ((Nat.pow_le_pow_left (by unfold width; omega) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))

end Voronoi.Rate
