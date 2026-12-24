import Voronoi.Anchors.Choose
import Voronoi.Orders.Space.Choose

/-!
# Inserting one union of children at each selected level
-/

namespace Voronoi.Spots

open Finset Exponent Exponent.Count Exponent.Spatial Log Anchors Orders.Space
open scoped Classical
noncomputable section

variable {E ι : Type} [MetricSpace E] {S : Finset E} {f : Grid S}
variable {x y z : E} {v u t k s D a : ℕ} {K R ε : ℝ} {w : E → ℕ}
variable {b : ℕ → E → Bool} {V : ι → Finset E} {T U : Finset ι}

/-- Keep levels congruent to s+1 modulo k, starting with the point level. -/
def layer (k s : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => s+1+i*k

theorem layer_step (small : s < k) (t : ℕ) :
    layer k s t ≤ layer k s (t+1) ∧ layer k s (t+1) ≤ layer k s t + k := by
  cases t <;> simp only [layer,Nat.succ_mul] <;> omega

theorem layer_next (small : s < k) (t : ℕ) :
    t ≤ layer k s t := by
  cases t with
  | zero => exact le_rfl
  | succ t =>
    have h := Nat.le_mul_of_pos_right t (by omega : 0 < k)
    rw [layer]
    omega

/-- Two groups at the intermediate level, distinguished by a bit on the finer cells. -/
def tag (f : Grid S) (k s : ℕ) (b : ℕ → E → Bool) (t : ℕ) (x : E) : E × Bool :=
  (f.point (layer k s ((t+1)/2)) x,
    if t % 2 = 0 then false else b (t/2) (f.point (layer k s (t/2)) x))

theorem finer (small : s < k) (h : f.point (layer k s (t/2)) x =
    f.point (layer k s (t/2)) y) : tag f k s b t x = tag f k s b t y := by
  have r : layer k s (t/2) ≤ layer k s ((t+1)/2) :=
    (monotone_nat_of_le_succ (fun i => (layer_step small i).1)) (by omega)
  simp only [tag,h,f.coarser r h]

def parts (f : Grid S) (small : s < k) (b : ℕ → E → Bool) : Partitions S (E × Bool) where
  point := tag f k s b
  first := by
    intro x _ y _ h
    simpa [tag,layer,f.first] using congrArg Prod.fst h
  next t x _ y _ h := finer small (congrArg Prod.fst h)
  root := by
    obtain ⟨i,a⟩ := f.root
    refine ⟨2*i,fun x hx y hy => finer small (f.coarser ?_ (a x hx y hy))⟩
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact layer_next small _

theorem grid_growth (f : Grid S) (t k : ℕ) : f.scale (t+k) = 16^k * f.scale t := by
  induction k with
  | zero => simp
  | succ k ih => rw [← Nat.add_assoc,f.step,ih,pow_succ',mul_assoc]

theorem span (small : s < k) (hx : x ∈ S) (hy : y ∈ S)
    (h : (parts f small b).point (t+1) x = (parts f small b).point (t+1) y) :
    dist x y ≤ 4*16^k*f.scale (layer k s (t/2)) := by
  let T := layer k s ((t+1+1)/2)
  have e : f.point T x = f.point T y := congrArg Prod.fst h
  have d : f.scale T ≤ 16^k * f.scale (layer k s (t/2)) := by
    rw [← grid_growth]
    apply f.grow
    unfold T
    rw [show (t+1+1)/2 = t/2+1 by omega]
    exact (layer_step small _).2
  have p := f.near T x hx
  rw [e] at p
  linarith only [d,p,f.near T y hy,dist_triangle_left x y (f.point T y)]

end
end Voronoi.Spots
