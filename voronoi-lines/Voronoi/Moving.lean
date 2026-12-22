import Voronoi.Moving.Count
import Voronoi.Anchors

/-!
# An upper bound on transverse empty circles under affine motion
-/

namespace Voronoi
open Kinetic Moving Set
open scoped Classical

/-- Count transverse empty cocircularities by center and time.
Several events can occur at one time. No genericity assumption on
the trajectories, beyond the definition of the events being counted. -/
theorem kinetic_delaunay_upper :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ n : ℕ, 1 ≤ n → ∀ a b : Fin n → EuclideanSpace ℝ (Fin 2),
    let E := {x : ℝ × EuclideanSpace ℝ (Fin 2) |
      FlipAt (fun i s => a i + s • b i) x.1 x.2}
    E.Finite ∧ (E.ncard : ℝ) ≤ C * (n:ℝ)^2 * (1 + Real.log (n:ℝ)) *
      (1 + Real.log (1 + Real.log (n:ℝ)))^k := by
  obtain ⟨C,k,p,u⟩ := line_voronoi_single_log
  refine ⟨C,k,p,?_⟩
  intro n hn a b E
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let bound := C * (n:ℝ)^2 * (1 + Real.log (n:ℝ)) *
    (1 + Real.log (1 + Real.log (n:ℝ)))^k
  have B (T : Finset (ℝ × Plane)) (s : (T : Set _) ⊆ E) : (T.card : ℝ) ≤ bound := by
    obtain ⟨L,h,d,dim,f,inj,g⟩ := lift_flips (a:=a) (b:=b) (T:=T) (fun _ q => s q)
    obtain ⟨fin,_,_,U⟩ := u L h dim
    let F (x : T) : Set Exponent.R3 := {f x}
    have J : Function.Injective F := fun _ _ e => inj (Set.singleton_injective e)
    have H := Set.ncard_le_ncard (t:=lineDiagram L) (s:=range F)
      (by rintro _ ⟨x,rfl⟩; exact g x) fin
    rw [Set.ncard_range_of_injective J,Nat.card_eq_fintype_card,Fintype.card_coe] at H
    rw [Fintype.card_fin] at d
    have r : 1 ≤ (L.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr h
    have c : (L.card:ℝ) ≤ n := by exact_mod_cast d
    have l := Real.log_nonneg r
    have m := Real.log_nonneg (show 1 ≤ 1 + Real.log (L.card:ℝ) by linarith)
    have ln := Real.log_nonneg (r.trans c)
    have mn := Real.log_nonneg (show 1 ≤ 1 + Real.log (n:ℝ) by linarith)
    refine (Nat.cast_le.mpr H).trans ?_
    refine le_trans (le_trans ?_ U) ?_
    · exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
    dsimp [bound]
    gcongr
  have f : E.Finite := by
    by_contra e
    obtain ⟨N,g⟩ := exists_nat_gt bound
    obtain ⟨T,s,d⟩ := Set.Infinite.exists_subset_card_eq e N
    exact g.not_ge (d ▸ B T s)
  refine ⟨f,?_⟩
  have q := B f.toFinset (by simp)
  rwa [← Set.ncard_coe_finset,Set.Finite.coe_toFinset] at q

end Voronoi
