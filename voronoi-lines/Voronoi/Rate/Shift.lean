import Voronoi.Rate.Record

/-!
# Common scale windows for all edges of a test graph
-/

namespace Voronoi.Rate

open RealAlgebra Polynomial Finset Filter Set
open scoped Classical Topology

variable {I J R S : Type*} [CommRing R] [CommRing S]
variable {A B : Type 1} {W : Type} [TopologicalSpace W]
variable {n m k : ℕ} {a b c d t x y z : ℝ}


open Context Exponent Exponent.Nearest

namespace Forward

open Series Count

variable {q l b : ℕ} {S : Sample R3} {G : TestGraph S q} {N : R3}
variable {K H p ξ u v M R D : ℝ} {w : Finset S.label → ℝ} {γ : Type}

variable {β : Type} {P : Data → ℝ → R3 → Prop} {O : Data → β → R3 → R3}

noncomputable def bundle (G : TestGraph S q) (N : R3) (H K c p : ℝ) (e : G.edge) : Data :=
  ⟨_,⟨Sides.ofEdge G G.A G.B e,N,H,K,c,9/p⟩⟩

def Shift (P : Data → ℝ → R3 → Prop) (O : Data → β → R3 → R3) (q k m : ℕ) :=
  ∀ {S : Sample R3} (G : TestGraph S q) (N : R3) (H K c p : ℝ), 2 ≤ p →
    ∃ C : Finset ℝ, C.card ≤ m ∧ ∀ u v, 0 < u → Safe C (p^k) u (2*v) →
      ∀ e, Transfers (P (bundle G N H K c p e)) (O (bundle G N H K c p e)) (9/p) u v

def count (q l : ℕ) := (9*q+6)^2*(9*q+6+2)^l

theorem shift_graph
    (h : ∀ (p : ℝ), 2 ≤ p → ∀ a : Data, 9/p ≤ a.2.δ →
      ∃ C : Finset ℝ, C.card ≤ (a.1+2)^l ∧ ∀ u v, 0 < u → Safe C (p^k) u (2*v) →
        Transfers (P a) (O a) a.2.δ u v) (q : ℕ) :
    Shift P O q k (count q l) := by
  intro S G N H K c p pp
  let a := bundle G N H K c p
  choose D d g using fun e => h p pp (a e) le_rfl
  refine ⟨univ.biUnion D,card_biUnion_le.trans ?_,?_⟩
  · have u := Finset.sum_le_sum (s:=univ) (g:=fun _ => (9*q+6+2)^l) fun e _ => d e
    rw [sum_const,card_univ,smul_eq_mul] at u
    exact u.trans (Nat.mul_le_mul_right _ G.few)
  · intro l r pl safe e
    exact g e _ _ pl (safe.mono (fun _ hz => mem_biUnion.mpr ⟨e,mem_univ _,hz⟩) le_rfl)

theorem tall_shift : ∃ k l : ℕ, ∀ q : ℕ, Shift tall reduced q k (count q l) := by
  obtain ⟨k,l,w⟩ := tall_forward
  exact ⟨k,l,shift_graph (P:=tall) (O:=reduced) w⟩

abbrev unitDir (_ : Data) (_ : Unit) : R3 → R3 := id

theorem polar_shift : ∃ k l : ℕ, ∀ q : ℕ, Shift polar unitDir q k (count q l) := by
  obtain ⟨k,l,w⟩ := polar_forward
  exact ⟨k,l,shift_graph (P:=polar) (O:=unitDir) w⟩

def Second (q m : ℕ) :=
  ∀ {S : Sample R3} (G : TestGraph S q) (w : Local.Units R3), Tall.CutsAt w G.A G.B G.edges G.l G.m m

theorem second_cost : ∃ k : ℕ, ∀ q, Second q ((width q+2)^k) := by
  obtain ⟨k,close⟩ := near_all
  obtain ⟨l,sep⟩ := slice_cost
  refine ⟨2+(k+l),?_⟩
  intro q S G u
  constructor
  · intro f O T r a v ξ
    obtain ⟨C,c,h⟩ := close (width q) _ (limit G) u.s f O T
      (Sum.elim (u.site ∘ G.A) (u.site ∘ G.B)) ξ
    refine ⟨C,c.trans ?_,fun k _ z i hi j hj _ => h i hi j hj z⟩
    rw [pow_add,sq]
    gcongr <;> omega
  · refine SeparatedCuts.at_scale (sep q) G _ _ _ ?_
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by unfold width; omega) _)
      ((Nat.pow_le_pow_left (by unfold width; omega) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))

end Forward


end Voronoi.Rate
