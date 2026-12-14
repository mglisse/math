import Voronoi.Log.Connect
import Voronoi.Log.Motion

/-!
# Independence of order for witnesses joined inside one band
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}

namespace Gate

open Set Exponent.Nearest LiftedSlice
open scoped unitInterval RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : α → Site E} {V : Finset α} {s : α → Bool} {i j k l : α}
variable {G : Gate E} {X Y Z : E} {L H : ℝ}

def inBand (G : Gate E) (A : α → Site E) (V : Finset α) (s : α → Bool)
    (i j : α) (L H : ℝ) :=
  {X | G.Visit A V s i j X ∧ G.level (A i) (A j) X ∈ Set.Icc L H}

theorem Motion.stable (p : G.Motion A V s i j X L H) (q : G.Motion A V s i j Y L H)
    (r : G.Motion A V s k l Z L H) (sk : Skew A) (diff : ¬ (i = k ∧ j = l))
    (join : JoinedIn (G.inBand A V s i j L H) X Y) :
    L ≤ H ∧ ((p.ribbon sk).Before (r.ribbon sk) → (q.ribbon sk).Before (r.ribbon sk)) ∧
      ((r.ribbon sk).Before (p.ribbon sk) → (r.ribbon sk).Before (q.ribbon sk)) := by
  obtain ⟨γ,h⟩ := join
  let B := γ.extend
  have good (t : ℝ) : B t ∈ G.inBand A V s i j L H := by
    have mem : B t ∈ Set.range γ := by rw [← γ.extend_range]; exact ⟨t,rfl⟩
    obtain ⟨u,e⟩ := mem
    rw [← e]
    exact h u
  have a := G.through (A i) (A j) B γ.continuous_extend (fun t => (good t).1.cuts)
    (fun t => (good t).1.center sk)
  refine ⟨p.mem.1.trans p.mem.2,
    Ribbon.connect ?_ ?_ (q.separate r sk diff) a.1 a.2 (fun t _ => (good t).2) ?_⟩
  · simpa only [B,Path.extend_zero] using p.meets sk
  · simpa only [B,Path.extend_one] using q.meets sk
  · rintro t _ ⟨u,_,lev,ang⟩
    exact diff ((good t).1.unique sk (r.win u) lev.symm ang.symm)

end Gate

end Voronoi.Log
