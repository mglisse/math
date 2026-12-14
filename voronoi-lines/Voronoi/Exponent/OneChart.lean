import Voronoi.Exponent.ChartCodes

/-!
# Counting on a single query chart

The test can be used either on all marks, or just on a selected
set of marks whenever the chart distances lie in separated annuli.
-/

namespace Voronoi.Exponent.Local

open Set Finset Count Nearest

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E} {q n D : ℕ} {G : TestGraph S q} {K ξ r κ : ℝ}
variable {s : Scale E} {O T P U Q R B : E} {f : Frame E} {δ γ σ η ε u b d μ : ℝ}
variable {A : Annuli n κ} {i j : Finset S.label} {x y : S.label}

variable {m l b' : ℕ} {F : S.label → S.label → Prop}

structure ChartRule (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q n l : ℕ) (K κ : ℝ) (χ : Option ℕ := none) : Prop where
  pos : 0 < κ
  apply : ∀ {S : Sample E χ} {s : Scale E} {O B : E} {F : S.label → S.label → Prop},
    ‖O‖ ≤ K → ∀ A : Annuli n κ, (∀ ⦃x y⦄, F x y →
      ∀ k, ∃ i, S.Hit i x y ∧ ContactBounds S s B K i ∧
        ‖S.Y s i-O‖ ∈ Icc (A.lo k) (A.hi k)) → Sparse univ F q l

theorem ChartTest.rule (test : ChartTest E q n K μ) (d : Spacing K μ κ)
    (code : ∀ (S : Sample E) (s : Scale E) (O B : E), Nonempty (ChartCode S s O B K μ m))
    (many : Fintype.card (Alphabet m)*(n+1) < b') :
    ChartRule E q b' (Series.price (Alphabet m) b') K κ := by
  refine ⟨d.positive,?_⟩
  intro S s O B F cap A w
  obtain ⟨C⟩ := code S s O B
  refine Sample.by_roles (S:=S) ?_ ?_
  · intro x y g
    obtain ⟨i,h,_⟩ := w g ⟨0,Nat.zero_lt_of_lt many⟩
    exact h.ne_color
  intro r t diff
  let P (c : Alphabet m) (k : Fin b') (x y : S.label) :=
    ∃ i, S.Hit i x y ∧ ContactBounds S s B K i ∧
      ‖S.Y s i-O‖ ∈ Icc (A.lo k) (A.hi k) ∧ C.tag i = c
  refine Sparse.steps P many ?_ ?_
  · intro x y g k
    obtain ⟨i,w,a,b⟩ := w g.2.2 k
    exact ⟨_,i,w,a,b,rfl⟩
  intro c u
  refine TestGraph.sparse diff (fun _ _ h => ⟨h.1.1,h.1.2.1⟩) ?_
  intro G h
  have picks (k) (e) := (h e).2 k
  unfold P at picks
  choose i p a z v using picks
  let chosen : Chosen G C (A.select u) :=
    ⟨i,p,a,z,fun k e j f => (v k e).trans (v j f).symm⟩
  obtain ⟨e⟩ := G.ne
  exact test.apply (chosen.observe e d cap) (chosen.hit 0 e)

theorem AnnularCuts.chart_rule [ProperSpace E] (cuts : AnnularCuts E q D) (seed : Frame E)
    (big : 1 ≤ K) : ∃ n l κ, ChartRule E q n l K κ := by
  obtain ⟨μ,t⟩ := cuts.chart_test seed big
  obtain ⟨m,c,h⟩ := mesh E K (half_pos t.pos)
  obtain ⟨κ,d⟩ := spacing K t.pos t.small
  exact ⟨_,_,κ,t.rule d (fun S s O B => chart_code S s O B big t.pos c h)
    (Nat.lt_succ_self _)⟩

def OneChart {χ : Option ℕ} (K : ℝ) (S : Sample E χ) : Prop :=
  ∃ (s : Scale E) (B : E), ∀ i ∈ S.M, ContactBounds S s B K i

theorem ChartRule.solve [ProperSpace E] (g : ChartRule E q n l K κ) :
    Solved (OneChart K) q (E:=E) := by
  let Single (S : Sample E) := ∀ i ∈ S.M, ∀ j ∈ S.M, j = i
  have simple : Solved Single q := Solved.single fun _ t => t
  refine simple.spatial (F:=E) g.pos n l ?_
  rintro S ⟨s,B,h⟩
  refine ⟨S.Y s,?_,?_⟩
  · intro i hi A
    refine Sparse.grow (g.apply (s:=s) (B:=B) (h i hi).query A ?_)
      (Nat.le_mul_of_pos_right _ (Budget.levels_pos S.n))
    intro x y f k
    obtain ⟨j,hj,d⟩ := f.2 k
    rw [dist_eq_norm] at d
    have p := Sample.hit hj
    exact ⟨j,p,h _ p.mem,d⟩
  · intro i hi
    apply represents
    intro j hj a ha
    obtain ⟨ja,je⟩ := mem_fiber.mp hj
    obtain ⟨aa,ae⟩ := mem_fiber.mp ha
    apply S.center_inj aa ja
    have eq := congrArg s.physical (ae.trans je.symm)
    simpa only [Sample.Y,s.physical_chart] using eq

theorem AnnularCuts.one [ProperSpace E] (cuts : AnnularCuts E q D) (seed : Frame E)
    (big : 1 ≤ K) : Solved (OneChart K) q (E:=E) := by
  obtain ⟨n,l,κ,r⟩ := cuts.chart_rule seed big
  exact r.solve

end Voronoi.Exponent.Local
