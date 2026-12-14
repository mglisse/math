import Voronoi.Log.ChartPanel

/-!
# A constant number of colors in a single chart for arbitrary target graph parameter
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
open Set Nearest Local
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E} {G : TestGraph S q} {K ξ r κ : ℝ} {D : ℕ}
variable {s : Scale E} {O T P U Q R B : E} {f g h : Frame E} {δ γ σ η ε u b d μ : ℝ}
variable {A : Annuli n κ} {a : ℕ → ℝ} {C : TestGraph S q → Prop}
variable {i j : Finset S.label} {x y : S.label} {J : ℝ}
variable {m l b' u' : ℕ} {F : S.label → S.label → Prop}

namespace Chart

theorem rule {χ : Option ℕ} (test : Test E q k K μ χ) (big : Middle.layers k ≤ n) (d : Spacing K μ κ)
    (code : ∀ (S : Sample E χ) (s : Scale E) (O B : E), Nonempty (ChartCode S s O B K μ m))
    (many : Fintype.card (Alphabet m)*(n+1) < b') :
    ChartRule E u' b' (16*((Fintype.card (Alphabet m))^b' * Display.cost n)) K κ χ := by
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
  let R (x y : S.label) := S.RolesAt r t F x y ∧ ∀ k, P c (u k) x y
  have roles : RoleGraph S R r t := ⟨diff,fun _ _ h => ⟨h.1.1,h.1.2.1⟩⟩
  by_cases used : ∃ x y, R x y
  · obtain ⟨x,y,pin⟩ := used
    have picks (k) (a b) (h : R a b) := h.2 k
    unfold P at picks
    choose! pick hit bound dist tag using picks
    have pn : 0 < n := lt_of_lt_of_le (Nat.succ_pos _) big
    let V := (A.select u).middle d.positive
    let T := Frame.direction (S.Y s (pick 0 x y)-O)
    have panel := test.apply (s:=s) (A:=V) (B:=B) (T:=T) pn (hit 0 x y pin)
    refine Panel.anchored roles big pin (panel.mono ?_)
    rintro G ⟨h,e,rfl,rfl⟩
    let chosen : Chosen G C (A.select u) :=
      ⟨fun k e => pick k (G.x e) (G.y e),fun k e => hit k _ _ (h e),
       fun k e => bound k _ _ (h e),fun k e => dist k _ _ (h e),
       fun k e j f => (tag k _ _ (h e)).trans (tag j _ _ (h f)).symm⟩
    exact ⟨chosen.observe e d cap,e,rfl,rfl⟩
  · exact Sparse.empty fun x y g => used ⟨x,y,g⟩

theorem chart_rule [ProperSpace E] (cuts : AnnularCuts E q D) (seed : Frame E)
    (big : 1 ≤ K) : ∃ n l κ, ∀ u, ChartRule E u n l K κ := by
  obtain ⟨μ,t⟩ := uniform cuts seed big
  obtain ⟨m,c,h⟩ := mesh E K (half_pos t.pos)
  obtain ⟨κ,d⟩ := spacing K t.pos t.small
  exact ⟨_,_,κ,fun _ => rule t le_rfl d (fun S s O B => chart_code S s O B big t.pos c h)
    (Nat.lt_succ_self _)⟩

end Chart

end Voronoi.Log
