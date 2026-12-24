import Voronoi.Rungs.Steps

/-!
# A sparse graph test using the true lengths of the chords
-/

namespace Voronoi.Rungs

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs
variable {b : Finset S.label → ℕ}
variable {f : Frame R3} {s₁ : Bool}
open Midpoints
variable {o : Bool}
open Synchrony
variable {q : ℕ} {I : Fin n → Finset S.label → S.label → S.label → Prop}

def Test (n : ℕ) (f : ℕ → ℕ) :=
  ∀ q (S : Sample R3 χ) a U (F : S.label → S.label → Prop)
    (I : Fin n → Finset S.label → S.label → S.label → Prop),
      Travel.Cap S U → Board S a I → (∀ x y, F x y → ∀ t, ∃ i, I t i x y) →
        Sparse univ F q (f (levels S.n))

/-- The factor is uniform in the aspect ratios, the comparison
regions, and the lengths of the unused chords. -/
theorem count_at {j₀ : ℕ} (V : Motion χ) (pv : Agreement.Bound j₀ (V.price V.need)) :
    ∃ n f, Agreement.Bound j₀ f ∧ Test (χ:=χ) (n+1) f := by
  obtain ⟨m,move₀⟩ := Travel.move V
  obtain ⟨b,⟨p⟩⟩ := net
  let l := 2*(Agreement.need (j₀+1) m)+1
  let n := Fintype.card (Bool → Bool)*l
  let f := (Agreement.Bound.sync (Fintype.card (Travel.Tests b)) j₀ m).mul pv
  refine ⟨n,_,(Agreement.Bound.const 16).mul ((Agreement.Bound.const (Fintype.card (Bool → Bool)^(n+1))).mul f),?_⟩
  intro q S a U F I cap B ok
  refine Sample.by_roles (S:=S) ?_ ?_
  · intro x y g
    obtain ⟨_,h⟩ := ok _ _ g 0
    exact (B.hit h).ne_color
  intro c d diff
  let step := fun (k : Bool → Bool) t x y =>
    ∃ i, I t i x y ∧ Predict S i x y (k false) ∧ Predict S i y x (k true)
  refine Sparse.steps step (Nat.lt_succ_self (Fintype.card (Bool → Bool)*l)) ?_ ?_
  · intro x y g t
    obtain ⟨i,u⟩ := ok _ _ g.2.2 t
    obtain ⟨s,h⟩ := predict S i x y
    obtain ⟨s',h'⟩ := predict S i y x
    exact ⟨fun z => if z then s' else s,i,u,h,h'⟩
  intro k r
  let G := fun x y => S.RolesAt c d F x y ∧ ∀ t, step k (r t) x y
  choose i u h z using fun t (e : Edges G) => e.property.2 t
  have side : Travel.SameSide G := by
    intro x e f v w
    let j (e : Edges G) : Edges (S.RolesAt c d F) := ⟨e.val,e.property.1⟩
    exact Travel.sameSide diff F (e:=j e) (f:=j f) v w
  exact Travel.synchronize (j₀:=j₀) cap p (setup B side (r:=r) (J:=i) (signs:=k) u h z)
    (fun G => move₀ q S G U k)

theorem count (V : Motion χ) : ∃ n f, Slow f ∧ Test (χ:=χ) (n+1) f := by
  obtain ⟨n,f,h,d⟩ := count_at V (V.slow _).iterated
  exact ⟨n,f,h.slow,d⟩

end
end Voronoi.Rungs
