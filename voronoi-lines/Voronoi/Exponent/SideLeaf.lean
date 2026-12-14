import Voronoi.Exponent.PlaneSeparated
import Voronoi.Exponent.SmallGraph

/-!
# One horizontal slice works for every comparison in Section 8.4
-/

namespace Voronoi.Exponent.NearFoot

open Set Finset Count Height Nearest Local
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E} {N X Y T O : E} {i j o : Finset S.label} {x y : S.label}
variable {α θ η κ ζ δ ρ ξ d t ω τ ε K : ℝ} {q n m l D : ℕ}
variable {u : Node S N} {G : TestGraph S q} {A : Annuli n κ}
variable {s : Scale E} {f g : Frame E}

namespace Visit

variable {a : Visit G u A d ρ ζ} {l₁ l₂ : G.J}

theorem slice (p : a.Valid) (cap : a.Small)
    (b : Accuracy ξ ω τ ρ ζ) (r : a.Rays g ω) (gap : 16 ≤ ω*κ)
    (wide : 80000 ≤ ξ^2*κ) (cuts : AnnularCuts E q D) (many : Tall.count q D ≤ n) :
    ∃ t : G.edge → ℝ, Comparisons.Consecutive G.edges t G.l ∧
      ∀ i j, 10000000*a.scale i ≤ a.scale j → Height.Split G.edges t G.m i j := by
  obtain ⟨C,count,sel⟩ := r.select b p gap (s:=a.thin p cap b) rfl rfl cuts
  let L : Finset (G.I × G.I) := univ
  let P (w : G.I × G.I) := a.Order g ω G.l w.1 w.2
  have total : C.card + L.card < (univ : Finset (Fin n)).card := by
    simp only [L,card_univ,Fintype.card_prod,Fintype.card_fin]
    have v := (Tall.many G D).trans_le many
    rw [← sq]
    exact (Nat.add_le_add count (Nat.pow_le_pow_left (Nat.le_add_right _ _) 2)).trans_lt v
  have unique : ∀ j ∈ L, ∀ i ∈ Finset.univ, ∀ k ∈ Finset.univ, ¬ P j i → ¬ P j k → i = k :=
    fun w _ _ _ _ _ => (a.flat_pair p cap b w.1 w.2).unique b p a.roleL r gap wide
  have fit : A.Fits ξ (2*(ζ*d)) :=
    ⟨b.px,b.tiny,by linarith only [wide],fun k => by linarith only [a.cap k]⟩
  obtain ⟨k,_,free,ready⟩ := select_run total fit.candidates.disj unique
  obtain ⟨w⟩ := sel k free
  refine ⟨w.param,Height.consecutive fun i j ne => ready (i,j) (mem_univ _) ne w,?_⟩
  intro i j far
  refine r.ordered p cap b gap far k ?_ w
  rintro rfl
  linarith only [a.scale_pos i,far]

end Visit

namespace Batch
variable {χ : Option ℕ} {S : Sample E χ} {u : Node S N} {G : TestGraph S q}

/-- At a fixed right endpoint a label that also occurs at a much larger
right endpoint has to be first or last among the left labels. -/
theorem extremes (a : Batch G u A d ρ ζ)
    (t : G.edge → ℝ) (left : Comparisons.Consecutive G.edges t G.l)
    (right : ∀ i j, 10000000*a.scale i ≤ a.scale j → Height.Split G.edges t G.m i j)
    (y : S.label) (U : Finset S.label)
    (hit : ∀ x ∈ U, G.Has x y ∧ ∃ z, G.Has x z ∧ 10000000*u.cost y ≤ u.cost z) :
    U.card ≤ 2 := by
  let Bad (x : G.edge) := G.y x = y ∧ G.x x ∈ U
  have no_mid (x c h : G.edge) (p : Bad x) (q : Bad c) (r : Bad h)
      (xc : G.x x ≠ G.x c) (ch : G.x c ≠ G.x h) (le : t x ≤ t c) (ge : t c ≤ t h) :
      False := by
    obtain ⟨z,⟨f,lc,rz⟩,far⟩ := (hit _ q.2).2
    have same := G.i.injective lc
    have a₁ : G.m x = G.m c := G.j.injective (p.1.trans q.1.symm)
    have a₂ : G.m h = G.m c := G.j.injective (r.1.trans q.1.symm)
    rw [← q.1,← rz] at far
    rcases right (G.m c) (G.m f) far with before|after
    · have lt := before h (mem_univ _) a₂ f (mem_univ _) rfl
      exact ch (congrArg G.i (left c (mem_univ _) h (mem_univ _) f (mem_univ _)
        ge lt.le same.symm))
    · have lt := after f (mem_univ _) rfl x (mem_univ _) a₁
      exact xc (congrArg G.i (same.symm.trans (left f (mem_univ _) x (mem_univ _) c (mem_univ _)
        lt.le le same)).symm)
  by_contra! h
  obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩ := Finset.two_lt_card_iff.mp h
  obtain ⟨x,rfl,hx⟩ := (hit _ hi).1
  obtain ⟨c,rfl,hc⟩ := (hit _ hj).1
  obtain ⟨z,rfl,hz⟩ := (hit _ hk).1
  have X : Bad x := ⟨hx,hi⟩
  have C : Bad c := ⟨hc,hj⟩
  have Z : Bad z := ⟨hz,hk⟩
  rcases le_total (t x) (t c) with e|e
  · rcases le_total (t c) (t z) with f|f
    · exact no_mid x c z X C Z ij jk e f
    rcases le_total (t x) (t z) with d|d
    · exact no_mid x z c X Z C ik jk.symm d f
    · exact no_mid z x c Z X C ik.symm ij d e
  · rcases le_total (t x) (t z) with f|f
    · exact no_mid c x z C X Z ij.symm ik e f
    rcases le_total (t c) (t z) with d|d
    · exact no_mid c z x C Z X jk ik.symm d f
    · exact no_mid z c x Z C X jk.symm ij.symm d e

end Batch
end Voronoi.Exponent.NearFoot
