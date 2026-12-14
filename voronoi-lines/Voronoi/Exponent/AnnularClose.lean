import Voronoi.Exponent.AnnularTrials

/-!
# The local close test on annuli of arbitrary width
-/

namespace Voronoi.Exponent

open Set Finset Count Local Nearest

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E} {q n D : ℕ} {G : TestGraph S q} {K ξ r κ : ℝ}

namespace Nearest.TestGraph

abbrev sites (G : TestGraph S q) := Sum.elim G.A G.B
abbrev links (G : TestGraph S q) := Link G.edges G.l G.m

theorem active (G : TestGraph S q) : Layers.Active G.links univ := by
  rintro (i|j) _
  · obtain ⟨e,rfl⟩ := G.usedL i
    exact ⟨.inr (G.m e),mem_univ _,e,mem_univ _,.inl ⟨rfl,rfl⟩⟩
  · obtain ⟨e,rfl⟩ := G.usedR j
    exact ⟨.inl (G.l e),mem_univ _,e,mem_univ _,.inr ⟨rfl,rfl⟩⟩

end Nearest.TestGraph

namespace Local

variable {s : Scale E} {O T : E} {f : Frame E} {δ γ σ η ε u b : ℝ}
variable {A : Annuli n κ} {a : ℕ → ℝ} {m : ℕ}

theorem Annular.initial (w : Annular s G O T δ A) (i : G.I ⊕ G.J) :
    ∃ Z : E, ‖Z‖ ≤ A.core ∧ ∀ j ∈ (univ : Finset (G.I ⊕ G.J)),
      s.f (G.sites j) (O+Z) ≤ s.f (G.sites i) (O+Z) := by
  obtain ⟨_,_,e,_,h⟩ := G.active i (mem_univ i)
  obtain ⟨X,p,win⟩ := w.start e
  refine ⟨X-O,p,?_⟩
  rw [add_sub_cancel]
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact fun _ hk => win.join.left hk
  · exact fun _ hk => win.join.swap.left hk

theorem Annular.trial (w : Annular s G O T δ A) (fine : A.Fits ξ r) (cap : r ≤ 1)
    (dir : Transverse f T u b) (target : 4*δ ≤ u*ξ) (k) :
    Trial s f O T G.sites univ G.links ξ A.core (A.interval k) := by
  refine ⟨fun _ ht => ⟨(fine.inside k ht).1,(fine.inside k ht).2.1.trans cap,
    (fine.inside k ht).2.2⟩,?_⟩
  rintro x _ y _ ⟨e,_,h⟩
  obtain ⟨t,ht,Y,c,z⟩ := w.outer k e
  have pair : PairWin s G.sites univ x y Y := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact z.join
    · exact z.join.swap
  obtain ⟨v,hv,g⟩ := c.hit ((A.lo_pos k).trans_le ht.1) dir target fine.tiny pair
  exact ⟨v,A.expand k ht hv,g⟩

theorem Annular.order (w : Annular s G O T δ A) (fine : A.Fits ξ r)
    (budget : CloseBudget K γ ξ σ m a δ r η ε)
    (dir : Transverse f T u b) (unit : ‖T‖ = 1) (margin : 1/K ≤ u)
    (axis : γ ≤ ‖s.P f.e‖)
    (bound : ∀ i, ‖s.v (G.sites i)‖ ≤ K)
    (aligned : ∀ i, Aligned f.N (s.A (G.sites i) O) K ξ)
    (cuts : AnnularCuts E q D) (many : D + (Fintype.card G.I + Fintype.card G.J)^2 < n) :
    G.Ordered := by
  have target := budget.target.trans (mul_le_mul_of_nonneg_right margin fine.pos.le)
  have size : 1 ≤ K*u := by
    rw [mul_comm]
    exact (div_le_iff₀ (zero_lt_one.trans_le budget.big)).mp margin
  obtain ⟨C,c,sel⟩ := cuts.close G s f O T ξ A
  have proper := G.proper (s.physical O)
  suffices h : Trials s O dir G.sites univ G.links K A.core ξ η ε univ A.interval C by
    obtain ⟨p,inj,st⟩ := h.order G.active
    exact ⟨p,fun _ _ eq => inj (mem_univ _) (mem_univ _) eq,st⟩
  refine ⟨unit,size,budget.width,budget.tiny,budget.small,budget.axis.trans axis,budget.acc,
    budget.narrow,fun i _ => bound i,fun i _ => aligned i,
    fun i _ j _ => proper.skew i j,fun i _ j _ => proper.angles i j,fun i _ => w.initial i,
    fine.candidates,?_,?_,fun k _ => w.trial fine budget.limit dir target k,sel⟩
  · simpa only [card_univ,Fintype.card_sum,Fintype.card_fin] using
      (Nat.add_le_add_right c _).trans_lt many
  · intro i _
    have h : A.lo i ≤ r := by linarith only [A.lo_pos i,A.valid i,fine.cap i]
    refine ⟨A.lo i,A.lo_pos i,A.center i,?_⟩
    linarith only [budget.err,mul_le_mul_of_nonneg_left h (show 0 ≤ 1+K^2 by positivity)]

end Local
end Voronoi.Exponent
