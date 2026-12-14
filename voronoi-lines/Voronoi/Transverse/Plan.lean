import Voronoi.Transverse.Annuli

/-!
# The joint position and diameter order
-/

namespace Voronoi.Transverse

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {n m k b q : ℕ}
variable {f g l : ℕ → ℕ} {S : Sample R3} {G : TestGraph S q} {N : R3}
variable {K H ξ C c η δ M R : ℝ} {D : ℕ}
variable {τ ε B D₀ : ℝ} {u v X Y U V : R3} {i j : Finset S.label} {x y : S.label}

variable {X₀ : Finset S.label → R3} {g₀ : Finset S.label → Finset S.label}

theorem Places.tally (a : Places S X₀ g₀) (hj : j ∈ S.M) (sep : Separated τ S)
    (test : ∀ T : Sample R3, Positioned T → Separated τ T →
      ∀ C : Series T T.d n R, Sparse univ C.record q (f (levels T.n)))
    (p : 1 ≤ R) (gap : 4000*R < K) (V : Motion) (many : 2*(V.need+n) < b)
    (A : Annuli b K) :
    Sparse univ (A.record (occurrences S.M) (reprPt S X₀ g₀) j) q
      (2^b*(V.price V.need (levels S.n)+f (levels S.n))) := by
  let G := A.record (occurrences S.M) (reprPt S X₀ g₀) j
  by_cases used : ∃ x y, G x y
  case neg => exact Sparse.empty fun x y h => used ⟨x,y,h⟩
  have large : 400 < K := by linarith only [p,gap]
  have len : Fintype.card Bool * (V.need+n) < b := by simpa using many
  rw [show 2^b = Fintype.card Bool ^ b by simp]
  refine Sparse.steps (observe S X₀ g₀ j A) len ?_ ?_
  · intro x y g t
    obtain ⟨i,u,v⟩ := g.2 t
    exact ⟨_,i,Sample.hit u,v,rfl⟩
  intro tag r
  cases tag
  · let z := fun t : Fin V.need => Count.tail r (Fin.castAdd n t)
    have mono : StrictMono z := fun _ _ e => (Count.tail r).strictMono (show
      Fin.castAdd n _ < Fin.castAdd n _ from e)
    have first (t) : 10*S.d (g₀ j) ≤ A.lo (z t) := by
      obtain ⟨x,y,g⟩ := used
      obtain ⟨i,u,l,c⟩ := g.2 (r 0)
      have hi := (Sample.hit (S:=S) u).mem
      have v := (A.lo_pos _).trans_le l
      rw [dist_comm] at v
      have w := (a.apart hj hi v).1
      rw [dist_comm] at w
      have d := a.groups.minimal j hj
      unfold thickness at d
      have lt : r 0 < z t := first_tail _ _
      linarith only [A.gaps lt,w,c,d,mul_lt_mul_of_pos_right large
        ((A.lo_pos (r 0)).trans_le (A.valid (r 0)))]
    refine ((a.moving hj V large z mono first).grow (Nat.le_add_right _ _)).mono ?_
    exact fun _ _ h t => h.2 (Fin.castAdd n t).succ
  · let z := fun t : Fin n => Count.tail r (Fin.natAdd V.need t)
    have mono : StrictMono z := fun _ _ e =>
      (Count.tail r).strictMono (Nat.add_lt_add_left e _)
    refine ((a.widths hj sep test p gap z mono (A:=A)).grow (Nat.le_add_left _ _)).mono ?_
    exact fun _ _ h t => h.2 (Fin.natAdd V.need t).succ

theorem grouped (V : Motion) (P : Angles) (pt : 0 < τ) :
    Feasible 0 (fun _ S => Separated τ S ∧ ∃ x g, Places S x g) := by
  obtain ⟨R,n,f,p,s,test⟩ := diameters V pt
  let b := 2*(V.need+n)+1
  let K := 4000*R+1
  have g : 4000*R < K := lt_add_one _
  have costs := (Slow.const (2^b)).mul ((V.slow V.need).add s)
  refine (Width.band_count V P).spatial_in (R3 × ℝ) (K:=K) (by linarith only [p,g]) b costs ?_
  rintro q S ⟨sep,x,u,a⟩
  exact ⟨reprPt S x u,fun _ hi A => a.tally hi sep (test q) p g V (Nat.lt_succ_self _) A,
    fun _ hi => represents (a.leaf hi)⟩

theorem count (V : Motion) (P : Angles) (pt : 0 < τ) :
    Feasible 0 (fun _ => Separated τ) := by
  refine Width.spaced_in (R3 × ℝ) (grouped V P pt) ?_
  intro _ S sep
  obtain ⟨u,h⟩ := S.choose_role 0
  let x := fun i => S.Q i (u i)
  refine ⟨_,_,_,spacing S x,?_⟩
  intro c i _ g t
  have sub : (S.piece c i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  exact ⟨sep.sub sub,x,g,t,fun j hj _ hl =>
    (S.s.mark _ (sub hj)).spread _ hl _ (h j (sub hj)).1⟩

end
end Voronoi.Transverse
