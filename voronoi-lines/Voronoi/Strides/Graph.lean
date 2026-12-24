import Voronoi.Strides.Angular

/-!
# A graph bound with no restrictions on movements between different pairs
-/

namespace Voronoi.Strides

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open ContactOrder hiding value
open Stations
variable {b : Frame R3} {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}

abbrev count (n : ℕ) := Fintype.card (Bool × Bool)*(2*n)+1
def fee (n : ℕ) (f : ℕ → ℕ) := fun h => (Fintype.card (Bool × Bool))^(count n)*f h
theorem fee_slow (n : ℕ) {f : ℕ → ℕ} (u : Slow f) : Slow (fee n f) := (Slow.const _).mul u

theorem sparse {A₀ : Fin (count n) → S.label → S.label → Finset S.label} {f : ℕ → ℕ}
    (p : Setup c ε η J) (g : Group S c J a t) (u : AngleTest (χ:=χ) c n f)
    (tiny : 100000000*c ≤ 1) (d : Rows S s ε t F A₀) (k : ℕ) :
    Sparse univ F k (fee n f (levels S.n)) := by
  obtain ⟨b,h⟩ := Stations.caps g.dir g.cap tiny
  let color := fun (e : Bool × Bool) r x y =>
    Predicts S b t (A₀ r x y) x e.1 ∧ Predicts S b t (A₀ r x y) y e.2
  refine Sparse.steps color (Nat.lt_succ_self _) ?_ ?_
  · intro x y w i
    have m := d.hit i w
    obtain ⟨a₁,l⟩ := signs g p.tiny h m.mem m.left
    obtain ⟨a₂,r⟩ := signs g p.tiny h m.mem m.right
    exact ⟨(a₁,a₂),l,r⟩
  intro o v
  let G := fun x y => F x y ∧ ∀ i, color o (v i) x y
  have q := d.select (G:=G) (fun _ _ l => l.1) (Count.tail v)
  exact q.angular p g (b:=b) (e:=o.1) (e':=o.2)
    (fun r _ _ l => (l.2 r.succ).1) (fun r _ _ l => (l.2 r.succ).2) u k

/-- The factor is a fixed polynomial in the double logarithm, independent
of both the radii and the ratio of the two relevant station ranges. -/
theorem graph (P : Angles χ) (pc : 0 < c) (high : 100*c ≤ (P.atQ 0).δ)
    (tiny : 100000000*c ≤ 1) :
    ∃ (l : ℕ) (w : ℕ → ℕ), Slow w ∧
    ∀ (k : ℕ) (S : Sample R3 χ) {ε η J s : ℝ} {a t : Finset S.label → ℝ}
      {F : S.label → S.label → Prop} {A₀ : Fin (l+1) → S.label → S.label → Finset S.label},
    Setup c ε η J → Group S c J a t → Rows S s ε t F A₀ → Sparse univ F k (w (levels S.n)) := by
  obtain ⟨n,f,h,u⟩ := Synchrony.local_test P pc high
  exact ⟨_,_,fee_slow (n+1) h, fun k _ _ _ _ _ _ _ _ _ p g d => sparse p g u tiny d k⟩

end
end Voronoi.Strides
