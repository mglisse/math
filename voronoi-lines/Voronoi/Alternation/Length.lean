import Voronoi.Alternation.Measure
import Voronoi.WalkTest

/-!
# Using polynomially many ranks for the overlap lengths
-/

namespace Voronoi.Alternation

open Fast Compression Finset Log Log.Cut Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {how : WalkTest.Method}
variable {α β ι : Type} {k r n b t h H M i j l m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {P : α → α → Prop} {a : Bool} {e f g x y z : α}
variable {c : α → ℕ} {v w : α → β} {p : α → ℝ} {B : Measure β h}
variable {U W : Finset ι} {N : ℕ}

open Exponent Exponent.Count
variable {X : ι → Measure β h} {D : Data α ι h}

def Drawn (X : ι → Measure β h) (v w : α → β)
    (E : Finset α) (W : Finset ι) (N k : ℕ) :=
  Checked E W N k fun i S => ∃ T z, Fit (X i) v w S T z

theorem Drawn.sub (u : Drawn X v w E W N k) (s : F ⊆ E) (l : U ⊆ W) :
    Drawn X v w F U N k := Checked.sub u s l le_rfl

theorem Drawn.swap (u : Drawn X v w E W N k) :
    Drawn (fun i => (X i).swap) w v E W N k := by
  intro S s sz U t p
  obtain ⟨i,m,T,z,d⟩ := u S s sz U t p
  exact ⟨i,m,T,z,d.swap⟩

theorem Drawn.reflect (u : Drawn X v w E W N k) :
    Drawn (fun i => (X i).rev) v w E W N k := by
  intro S s sz U t p
  obtain ⟨i,m,T,z,d⟩ := u S s sz U t p
  exact ⟨i,m,T,_,d.rev⟩

theorem room (how : WalkTest.Method) (r : ℕ) : 2 ≤ WalkTest.size how r := WalkTest.fits how r

theorem Drawn.within (u : Drawn X v w E W N k) (s : SimplePair v w E)
    (n : 2 ≤ N) (t : k < W.card)
    (r : ∀ e ∈ E, ∀ i ∈ W, ((X i).L (v e)).within ((X i).R (w e))) : Thin v w E 1 := by
  refine Thin.of_charged ⟨star E v,fun _ => ∅,?_,by simp,
    fun _ m => Or.inl (mem_filter.mpr ⟨m,rfl⟩)⟩
  intro x
  apply card_le_one.mpr
  intro e m f h
  obtain ⟨a,l⟩ := mem_filter.mp m
  obtain ⟨b,y⟩ := mem_filter.mp h
  have z : ({e,f} : Finset α) ⊆ E := insert_subset a (singleton_subset_iff.mpr b)
  obtain ⟨i,w,T,p,g⟩ := u _ z ((card_insert_le e {f}).trans (by simpa using n)) _ Subset.rfl t
  exact g.same (restricted s z) (by simp) (by simp) (l.trans y.symm) (r e a i w) (r f b i w)

theorem Drawn.crossing [Fintype ι] (u : Drawn X v w E W (WalkTest.size how r) k) (s : SimplePair v w E)
    (many : WalkTest.layers how k r < W.card)
    (z : ∀ e ∈ E, ∀ i ∈ W, Cross (X i) (v e) (w e)) :
    Thin v w E (WalkTest.cost how (Fintype.card ι) r (2^h)) := by
  refine WalkTest.count (V:=roles v w) (D:=fun i => tint (X i) v w) ?_ many
  intro S a sz U b c
  obtain ⟨i,m,T,x,t⟩ := u S a sz U b c
  exact ⟨i,m,clear t (restricted s a) (fun _ e => z _ (a e) _ (b m)) _⟩

end
end Voronoi.Alternation
