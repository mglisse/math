import Voronoi.Anchors.Pass

/-!
# Extracting separated ranges or a constant run
-/

namespace Voronoi.Anchors

open Finset Exponent Exponent.Count Nearest Budget Orders Short Polar
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {k m b n h D r q l : ℕ} {K R H c C δ M ε s η : ℝ} {N : R3}
variable {L B : ℝ} {a : Finset S.label → ℝ}

namespace Blocks

def entry (t : Fin n) (k : Fin (b+3)) : Fin (n*(b+3)) :=
  ⟨t.val*(b+3)+k.val, by
    have le := Nat.mul_le_mul_right (b+3) (show t.val+1 ≤ n from t.isLt)
    rw [Nat.add_mul,one_mul] at le
    omega⟩

theorem inside (t : Fin n) {i j : Fin (b+3)} (h : i < j) : entry t i < entry t j :=
  Nat.add_lt_add_left h _

theorem before {t u : Fin n} (lt : t < u) (i j : Fin (b+3)) : entry t i < entry u j := by
  have le := Nat.mul_le_mul_right (b+3) (show t.val+1 ≤ u.val from lt)
  rw [Nat.add_mul,one_mul] at le
  change _ + i.val < _ + j.val
  omega

/-- Each block has a selected step, two guards, and b internal steps between
the guards. If any two guard values coincide, the internal steps are flat.
Otherwise every block provides a strict increase. -/
theorem selection {α : Type} (part : Fin (n*(b+3)) → Finset α) (a : α → ℤ)
    (full : ∀ t, (part t).Nonempty)
    (ord : ∀ ⦃t u⦄, t < u → ∀ i ∈ part t, ∀ j ∈ part u, a i ≤ a j) :
    (∃ f : Fin n → Fin (n*(b+3)),
      ∀ ⦃t u⦄, t < u → ∀ i ∈ part (f t), ∀ j ∈ part (f u), a i < a j) ∨
    (∃ f : Fin b → Fin (n*(b+3)), StrictMono f ∧ ∃ v, ∀ t, ∀ i ∈ part (f t), a i = v) := by
  let l (t : Fin n) := entry t (⟨1,by omega⟩ : Fin (b+3))
  let r (t : Fin n) := entry t (Fin.last (b+2))
  by_cases flat : ∃ t, ∃ i ∈ part (l t), ∃ j ∈ part (r t), a i = a j
  · obtain ⟨t,i,hi,j,hj,e⟩ := flat
    let m (s : Fin b) := (⟨s.val+2,by omega⟩ : Fin (b+3))
    refine .inr ⟨fun s => entry t (m s),?_,a i,?_⟩
    · exact fun _ _ h => inside t (Nat.add_lt_add_right h _)
    intro s x hx
    have one : l t < entry t (m s) := inside t (show 1 < s.val+2 by omega)
    have two : entry t (m s) < r t := inside t (show s.val+2 < b+2 by omega)
    exact le_antisymm ((ord two x hx j hj).trans_eq e.symm) (ord one i hi x hx)
  refine .inl ⟨fun t => entry t 0,?_⟩
  intro t u lt x hx y hy
  obtain ⟨i,hi⟩ := full (l t)
  obtain ⟨j,hj⟩ := full (r t)
  have ord' : a i ≤ a j := ord (show l t < r t from inside t (show 1 < b+2 by omega)) i hi j hj
  have jump := lt_of_le_of_ne ord' (fun e => flat ⟨t,i,hi,j,hj,e⟩)
  exact lt_of_le_of_lt (ord (show entry t 0 < l t from inside t (show (0:ℕ) < 1 by decide)) x hx i hi)
    (jump.trans_le (ord (before lt _ _) j hj y hy))

end Blocks

end
end Voronoi.Anchors
