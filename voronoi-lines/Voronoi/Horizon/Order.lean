import Voronoi.Horizon.Annulus

/-!
# A common ball and widely separated cell radii
-/

namespace Voronoi.Horizon

open Finset SpatialTree Exponent Exponent.Count Exponent.Spatial
open scoped Classical
noncomputable section

variable {E ι γ : Type} [MetricSpace E] {S : Finset E} {f : Levels S} {A B C : Node f}
variable {K a b c r R : ℝ} {D n m h : ℕ} {u v t : Fin n}
variable {w : Node f → ℕ} {x : E}
variable {cell : ι → Node f} {X : ι → Bool → E}
variable {g : Fin n → γ → ι} {O : E} {s : ℝ} {a₀ : Fin m → γ → ι}

/-- The order on steps here is by increasing radii. -/
structure Ranges (cell : ι → Node f) (X : ι → Bool → E) (g : Fin n → γ → ι)
    (O : E) (s R : ℝ) : Prop where
  pos : 0 < s
  near : ∀ t u e, dist (X (g t u) e) O ≤ s
  low : ∀ t u, R*s ≤ (cell (g t u)).radius
  grow : ∀ i j, i < j → ∀ u v, R*(cell (g i u)).radius ≤ (cell (g j v)).radius

def Covered (cell : ι → Node f) (X : ι → Bool → E) (g : Fin n → γ → ι) :=
  ∀ i j u e, dist (cell (g i u)).center (X (g j u) e) ≤ 100*(cell (g i u)).radius

def Ordered (w : Node f → ℕ) (cell : ι → Node f) (g : Fin n → γ → ι) :=
  ∀ i j, i < j → ∀ u v, w (cell (g i u)) < w (cell (g j v))

def steps (D n : ℕ) := Anchors.amount 0 D (n+1)

theorem select [Fintype γ] [Nonempty γ] (ord : Branches.Traversal w)
    (h : 1 ≤ R) (pack : Packing (E × ℝ) (64*gap R+2) D)
    (num : steps D n ≤ m) (sorted : Ordered w cell a₀) (z : Covered cell X a₀) :
    ∃ (O : E) (s : ℝ) (b : Fin n → Fin m),
      Ranges cell X (fun t => a₀ (b t)) O s R := by
  obtain ⟨B,d,b,r⟩ := Node.select ord (a:=fun t u => cell (a₀ t u)) sorted
    (by linarith only [plenty h] : 0 < gap R) pack (show Anchors.amount 0 D (n+1) ≤ m from num)
  have pd (t) := (d.lo_pos t).trans_le (d.valid t)
  have l (i : Fin n) (u) : d.lo i.succ ≤ 200*(cell (a₀ (b i.succ) u)).radius :=
    larger (d.lo_pos 0) (r 0 u) (z _ (b i.succ) u false) (z _ _ u false)
      (r i.succ u).1 ((mul_le_mul_of_nonneg_right (plenty h) (pd 0).le).trans (d.gaps (Fin.succ_pos i)))
  refine ⟨B.center,201*d.hi 0,fun t => b t.succ,mul_pos (by norm_num) (pd _),?_,?_,?_⟩
  · intro t u e
    exact origin (d.lo_pos _) (r 0 u) (z _ _ u e)
  · intro t u
    exact scale (pd _).le le_rfl h (l t u) (d.gaps (Fin.succ_pos t))
  intro i j v u t
  have a := (small (d.lo_pos _) (r i.succ u)).1
  exact scale (pd _).le (by linarith only [a,pd i.succ]) h (l j t)
    (d.gaps (Fin.succ_lt_succ_iff.mpr v))

theorem Ranges.strict (x : Ranges cell X g O s R) (h : 1 < R)
    (e : t < u) (a b : γ) : (cell (g t a)).radius < (cell (g u b)).radius :=
  (lt_mul_of_one_lt_left (cell (g t a)).pos h).trans_le (x.grow _ _ e a b)

theorem Ranges.reverse {b' : Fin n → Fin m} (x : Ranges cell X (fun i => a₀ (b' i)) O s R)
    (h : 1 < R) (ord : Branches.Traversal w) (sorted : Ordered w cell a₀)
    {r : ι → Node f} (branch : ∀ i j u, cell (a₀ i u) ≤ r (a₀ j u)) (a : γ)
    (e : t < u) : b' u < b' t := by
  have z : (cell (a₀ (b' t) a)).height < (cell (a₀ (b' u) a)).height :=
    f.strict.lt_iff_lt.mp (x.strict h e a a)
  have q := Node.compare (branch (b' u) (b' t) a) (branch (b' t) (b' t) a) z.le
  rcases lt_trichotomy (b' u) (b' t) with d|d|d
  · exact d
  · rw [d] at z
    exact (lt_irrefl _ z).elim
  exact ((sorted _ _ d a a).not_ge (ord.mono q)).elim

end
end Voronoi.Horizon
