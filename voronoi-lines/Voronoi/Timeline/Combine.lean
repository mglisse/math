import Voronoi.Timeline.Local
import Voronoi.Timeline.Partition

/-!
# The two inductions for the weighted interval estimate
-/

namespace Voronoi.Timeline

open Finset
open scoped Classical
noncomputable section

variable {α β ι κ : Type} [Fintype α] [LinearOrder ι] [LinearOrder κ]
variable {H G E F : Finset (α × α)} {A B : α × α → Finset ι}
variable {P : α → Finset ι} {T : Finset ι} {U : Finset κ} {z : ι → κ}
variable {a b d k m n r s t u D X Y Z : ℕ}

variable {q i : ℕ}

theorem coefficients {a b h w x y : ℕ}
    (j : u * a + u * h ≤ u * w + h) (k : h ≤ w) (r : 2 ≤ q)
    (fr : Z * (u * q * x + u * q * D * a) + 2 * Z * D * w ≥ b)
    (l : (Z * q) * u * y + ((Z * q) * u + i * (Z * q)) * D * h ≥ t) :
    b + t ≤ (Z * q) * u * (x + y) +
      ((Z * q) * u + (i + 2) * (Z * q)) * D * w := by
  have v := Nat.mul_le_mul_right (Z * q * D) j
  have v' := Nat.mul_le_mul_right ((i+1) * (Z * q) * D) k
  have v'' := Nat.mul_le_mul_right (Z * D * w) r
  linarith only [v,v',v'',fr,l]

theorem combine (p : 0 < m) (q₂ : 2 ≤ q) (pZ : 1 ≤ Z)
    (s : Estimate b m Z Z) (t : Estimate (b+1) n (u*q) (u*q))
    (h : Estimate (b+1) m ((Z*q)*u) ((Z*q)*u + i*(Z*q))) :
    Estimate (b+1) (m*n) ((Z*q)*u) ((Z*q)*u + (i+2)*(Z*q)) := by
  intro α ι _ _ E A P T D size a v l c
  obtain ⟨z,g,small⟩ := partition size p
  let F := E.filter (multiple A z)
  let H := E.filter (fun e => ¬ multiple A z e)
  have f : F ⊆ E := filter_subset _ _
  have j : H ⊆ E := filter_subset _ _
  have one := local_cost h (l.sub j fun _ _ => Subset.rfl) g (fun e he => a e (j he)) v
    (c.sub j fun _ _ => Subset.rfl) (fun _ he => (mem_filter.mp he).2) small
    (Nat.mul_le_mul_right u (q₂.trans (Nat.le_mul_of_pos_left _ pZ)))
  have many := global_cost s (l.sub f fun _ _ => Subset.rfl) g (fun e he => a e (f he)) v
    (c.sub f fun _ _ => Subset.rfl) (fun _ he => (mem_filter.mp he).2) small
  have x : mass F (contract z A) ≤ u*q*F.card + u*q*D*weight (contract z P) :=
    t (card_range n).le (fun e he => g.image (a e (f he))) (fun x => g.image (v x))
      ((l.contract g a).sub f fun _ _ => Subset.rfl)
      ((c.contract g a v).sub f fun _ _ => Subset.rfl)
  rw [split_mass (multiple A z),← card_filter_add_card_filter_not (s:=E) (multiple A z)]
  exact coefficients (share u g v) (heavy_le u g v) q₂
    (many.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ x) _)) one

end
end Voronoi.Timeline
