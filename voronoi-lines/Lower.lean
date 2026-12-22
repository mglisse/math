import Cubic.Lower
import Voronoi.Cubics
import Voronoi.Switches
import Voronoi.Lower.Inverse
import Mathlib.Tactic.ComputeDegree

/-!
# A superquadratic lower bound for Euclidean lines in three dimensions

The only external theorem about envelopes used here is `Cubic.lower`, from
A. J. Maley and ChatGPT 6.3, Superlinear lower envelopes of cubic polynomials,
https://doi.org/10.5281/zenodo.25240628. Run `bash check-lower.sh`.

We convert the coefficients, compare the two Ackermann conventions, and use
one adjacent pair of almost vertical lines per copy of the word. See `CUBICS.md`.
-/

namespace Voronoi.Lower

open Polynomial
noncomputable section

def poly (p : Cubic.PolyField ℝ) : Polynomial ℝ :=
  C p.a*X^3 + C p.b*X^2 + C p.c*X + C p.d

theorem poly_eval (p : Cubic.PolyField ℝ) (x : ℝ) :
    (poly p).eval x = p.eval x := by simp [poly,Cubic.PolyField.eval]

theorem poly_degree (p : Cubic.PolyField ℝ) : (poly p).natDegree ≤ 3 := by
  unfold poly
  compute_degree!

/-- Compare the positive-index Hart–Sharir rows with Mathlib's function. -/
theorem rows {k t : ℕ} (a : 1 ≤ k) (b : 1 ≤ t) : Cubic.A k t ≤ ack (k+1) t := by
  induction k,a using Nat.le_induction generalizing t with
  | base => rw [Cubic.A_one,ack_two]; omega
  | succ k a ih =>
    induction t,b using Nat.le_induction with
    | base =>
      rw [Cubic.A_single]
      exact (by simp : 2 ≤ ack 0 1).trans (ack_mono_left _ (Nat.zero_le _))
    | succ t b h =>
      have e := Cubic.A_lower (k+1) t
      rw [Cubic.A_step a b,ack_succ_succ]
      exact (ih (by omega)).trans (ack_mono_right _ h)

theorem realize {n r : ℕ} (p : Cubic.WordField ℝ n (r+2)) (m : ℕ) :
    ∃ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))),
      L.card = n+m+1 ∧ (∀ i ∈ L, Module.finrank ℝ i.direction = 1) ∧
        lineGeneralPosition L ∧ m*r ≤ (lineDiagram L).ncard := by
  obtain ⟨P,z,w,_,_,inc,diff,win⟩ := p
  refine cubics_to_generic_lines (fun i => poly (P i)) (fun _ => poly_degree _) z inc w diff ?_ m
  intro i j e
  rw [poly_eval,poly_eval]
  exact win i j e

/-- The factor 30 covers packing, two unused samples and integer rounding. -/
theorem copies {n m k s : ℕ} (hn : 10 ≤ n) (low : 5 ≤ k)
    (w : 2*k*n ≤ 4*s+5*n) (hm : n-1 ≤ m) (hm' : m ≤ n) :
    2 ≤ s ∧ (n+m+1)^2*(k+1) ≤ 30*(m*(s-2)) := by
  have a : 5*n ≤ k*n := Nat.mul_le_mul_right _ low
  have e : (k+1)*n ≤ 6*(s-2) := by
    rw [add_mul,one_mul]
    rw [mul_assoc] at w
    omega
  have q : (n+m+1)^2 ≤ 5*(m*n) := by
    have r : n ≤ m+1 := by omega
    nlinarith
  refine ⟨by rw [mul_assoc] at w; omega,?_⟩
  exact (Nat.mul_le_mul_right _ q).trans (by
    linarith only [Nat.mul_le_mul_left m e])

theorem prepare (N : ℕ) (n₀ : 10 ≤ N/2) (u : 5 ≤ Cubic.alpha (N/2)) :
    ∃ n m r : ℕ, n+m+1 = N ∧ Cubic.WordField ℝ n (r+2) ∧
      N^2*inverseAckermann N ≤ 30*(m*r) := by
  let n := N/2
  let m := N-n-1
  let k := Cubic.alpha n
  have eq : n+m+1 = N := by unfold m n; omega
  obtain ⟨s,w,q⟩ := Cubic.lower ℝ u
  obtain ⟨p,h⟩ := copies (m:=m) n₀ u q (by unfold m n; omega) (by unfold m n; omega)
  have a : inverseAckermann N ≤ k+1 := by
    apply inverse_le
    have ka : 5 ≤ k := u
    exact (show N ≤ 2*n+1 by unfold n; omega).trans
      (diagonal (by omega) ((Cubic.alpha_spec n).2.trans (rows (by omega) (by omega))))
  have e : s = s-2+2 := by omega
  rw [e] at w
  rw [eq] at h
  exact ⟨n,m,s-2,eq,w,(Nat.mul_le_mul_left _ a).trans h⟩

theorem words :
    ∃ n₀ : ℕ, ∀ N ≥ n₀, ∃ n m r : ℕ, n+m+1 = N ∧ Cubic.WordField ℝ n (r+2) ∧
      N^2*inverseAckermann N ≤ 30*(m*r) := by
  obtain ⟨k,h⟩ := Cubic.alpha_large
  exact ⟨2*(k+10),fun n e => prepare n (by omega) (h _ (by omega))⟩

end
end Voronoi.Lower

namespace Voronoi
open Lower

/-- For every sufficiently large n there are n lines in general position in
Euclidean three-space with at least n² α(n) / 30 connected features. -/
theorem line_voronoi_lower :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∃ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))),
      L.card = n ∧ (∀ i ∈ L, Module.finrank ℝ i.direction = 1) ∧
        lineGeneralPosition L ∧ n^2*inverseAckermann n ≤ 30*(lineDiagram L).ncard := by
  obtain ⟨k,h⟩ := words
  refine ⟨k,fun n e => ?_⟩
  obtain ⟨_,m,_,eq,w,q⟩ := h n e
  obtain ⟨L,card,dim,g,size⟩ := realize w m
  exact ⟨L,card.trans eq,dim,g,q.trans (Nat.mul_le_mul_left _ size)⟩

/-- The same order of growth is necessary for vertices alone, and for
distinct triples and quartets of labels even when each is counted once. -/
theorem line_voronoi_vertices_lower :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∃ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))),
      L.card = n ∧ (∀ i ∈ L, Module.finrank ℝ i.direction = 1) ∧
        lineGeneralPosition L ∧
        n^2*inverseAckermann n ≤ 30*{x | (nearestLines L x).ncard = 4}.ncard ∧
        {x | (nearestLines L x).ncard = 4}.ncard ≤ (lineDiagram L).ncard ∧
        ∀ t : ℕ, t = 3 ∨ t = 4 →
          n^2*inverseAckermann n ≤ 90*{S : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) |
            S.ncard = t ∧ ∃ x, nearestLines L x = S}.ncard := by
  obtain ⟨k,h⟩ := words
  refine ⟨k,fun n e => ?_⟩
  obtain ⟨a,m,r,eq,⟨P,z,w,_,_,inc,diff,win⟩,q⟩ := h n e
  have cmp (i) (j) (d : j ≠ w i) :
      (poly (P (w i))).eval (z i) < (poly (P j)).eval (z i) := by
    rw [poly_eval,poly_eval]
    exact win i j d
  obtain ⟨L,card,dim,g,v,u,b⟩ := cubics_to_vertices (r:=r+1) (fun i => poly (P i))
    (fun _ => poly_degree _) z inc w (fun j => diff j.castSucc j.succ rfl) cmp m
  have s : m*r ≤ m*(r+1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  refine ⟨L,card.trans eq,dim,g,q.trans (Nat.mul_le_mul_left _ (s.trans v)),u,?_⟩
  intro t ht
  have a := b t ht
  omega

/-- Even on generic inputs, the number of connected features divided by the
square of the number of lines is unbounded on every tail. -/
theorem line_voronoi_superquadratic (C : ℝ) (N : ℕ) :
    ∃ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))),
      N ≤ L.card ∧ (∀ i ∈ L, Module.finrank ℝ i.direction = 1) ∧
        lineGeneralPosition L ∧ C * (L.card : ℝ)^2 < ((lineDiagram L).ncard : ℝ) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (30*C)
  obtain ⟨a,h⟩ := line_voronoi_lower
  let n := a+N+ack k k+1
  obtain ⟨L,card,dim,g,size⟩ := h n (by unfold n; omega)
  refine ⟨L,by rw [card]; unfold n; omega,dim,g,?_⟩
  rw [card]
  have hi : k < inverseAckermann n := inverse_gt (by unfold n; omega)
  have he : 30*C < (inverseAckermann n : ℝ) :=
    hk.trans (by exact_mod_cast hi)
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by unfold n; omega)
  have m : (n : ℝ)^2 * inverseAckermann n ≤ 30*((lineDiagram L).ncard : ℝ) := by
    exact_mod_cast size
  linarith only [m,mul_lt_mul_of_pos_left he (pow_pos hn 2)]

end Voronoi

#print axioms Cubic.lower
#print axioms Voronoi.cubics_to_generic_lines
#print axioms Voronoi.cubics_to_vertices
#print axioms Voronoi.line_voronoi_lower
#print axioms Voronoi.line_voronoi_vertices_lower
#print axioms Voronoi.line_voronoi_superquadratic
