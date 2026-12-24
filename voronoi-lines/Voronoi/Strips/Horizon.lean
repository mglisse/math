import Voronoi.Strips.Common

/-!
# Covered contacts with separate choices of rows
-/

namespace Voronoi.Strips

open Finset SpatialTree Exponent Exponent.Count Exponent.Spatial
open scoped Classical
noncomputable section

variable {E ι γ β : Type} [MetricSpace E] {S : Finset E} {f : Levels S} {A B C : Node f}
variable {K H R : ℝ} {D n m h b t : ℕ} {O : E}
variable {w : Node f → ℕ} {a : Fin m → γ → Node f} {T : Finset (Fin m)}

variable {cell : ι → Node f} {X : ι → Bool → E}
variable {g : Fin m → γ → ι}

theorem anchor (z : Horizon.Covered cell X g) {i : Fin m} (j : Fin m) (u : γ) (e : Bool)
    (l : A < cell (g i u)) :
    dist (X (g j u) e) A.center ≤ 102*A.radius := by
  have v := z i j u e
  have a : (cell (g i u)).radius ≤ A.radius := f.strict.monotone (Node.higher l.le)
  have c : dist A.center (cell (g i u)).center ≤ 2*A.radius := Node.close l.le
  linarith only [v,a,c,dist_triangle_left (X (g j u) e) A.center (cell (g i u)).center,
    dist_comm (X (g j u) e) (cell (g i u)).center,dist_comm A.center (cell (g i u)).center]

theorem select [Fintype γ] [Nonempty γ] (ord : Branches.Traversal w)
    (h : 1 ≤ R) (pack : Packing (E × ℝ) (64*Horizon.gap R+2) D)
    (num : steps D n ≤ m) (sorted : Horizon.Ordered w cell g) (z : Horizon.Covered cell X g) :
    ∃ (O : E) (s : ℝ) (b : Fin n → γ → Fin m),
      Horizon.Ranges cell X (fun t v => g (b t v) v) O s R := by
  let r : Fin m := ⟨0,lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) num⟩
  have l : 1 ≤ 640000*R := by linarith only [h]
  have p : Packing (E × ℝ) (100*(640000*R)+2) D := by
    convert pack using 1
    unfold Horizon.gap
    ring
  obtain ⟨d,i,P,c,k,b,u⟩ := series (a:=fun j v => cell (g j v)) ord sorted
    (by norm_num : (1:ℝ) ≤ 100) l p num (fun v => X (g r v) false) Eq
    (fun v => ⟨v,rfl⟩) (by rintro j x _ rfl; exact z j r x false)
  have mem (j v) := u j v v rfl
  refine ⟨P.center,102*d.core,b,mul_pos (by norm_num) d.core_pos,?_,?_,?_⟩
  · intro j v e
    exact (anchor z _ _ e (k v)).trans (mul_le_mul_of_nonneg_left c (by norm_num))
  · intro j v
    apply le_trans _ (mem j v).1
    exact le_trans (by linarith only [mul_nonneg (zero_le_one.trans h) d.core_pos.le]) (d.near j)
  intro j j' e x y
  apply le_trans _ (mem j' y).1
  apply le_trans _ (d.gaps e)
  exact mul_le_mul (by linarith only [h]) (mem j x).2 (cell _).pos.le
    (zero_le_one.trans l)

end
end Voronoi.Strips
