import Voronoi.Local.Pins

/-!
# The graph test after fixing the small cell
-/

namespace Voronoi.Local

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {b : Frame R3} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
variable {A₀ : Finset R3} {C₀ : Finset S.label → Finset R3} {r₀ : Finset S.label → ℕ}
variable {F₀ : Finset (Finset S.label)} {o : Finset S.label → Finset S.label}
open Stations
variable {B : Stations.Data S.label} {m₀ : ℕ}

abbrev choices (m n : ℕ) := Fintype.card (Fin (m*2+1))*Stations.needed n

def pay (m n : ℕ) (f : ℕ → ℕ) (h : ℕ) :=
  Fintype.card (Fin (m*2+1))^(choices m n+1)*Stations.outer n f h

theorem pay_slow (m n : ℕ) (slow : Slow f) : Slow (pay m n f) :=
  (Slow.const _).mul (Stations.outer_slow n slow)

namespace Layout
variable (v : Layout S c ε η J B C₀)
include v

theorem sub (b : I ⊆ S.M) : Layout (S.within I b) c ε η J B C₀ := by
  obtain ⟨Z,h,u⟩ := v.grid
  exact ⟨v.setup,fun _ a => v.size _ (b a),fun _ a => v.mem _ (b a),
    ⟨Z,h,fun _ a => u _ (b a)⟩,fun _ t => v.plan _ (t.trans b)⟩

theorem pin_test (pack : Spatial.Packing R3 3 m) (q : ℕ) (test : AngleTest (χ:=none) c n f)
    (O : R3) (s : ℝ) (U : Fin (choices m n+1) → Finset (Finset S.label))
    (gap : ∀ ⦃j k⦄, j < k → ∀ i ∈ U j, ∀ l ∈ U k, 2*B.size i ≤ B.size l)
    (cover : ∀ x y, F x y → ∀ r, ∃ i ∈ U r, ∃ z, PinAt (S.inUnits O one_pos) B ε s i x y z) :
    Sparse univ F q (pay m n f (levels S.n)) := by
  obtain ⟨W,sub₀,ok,seen⟩ := v.zones pack O s
  let flag (l : Fin (m*2+1)) r x y := ∃ i ∈ U r, i ∈ W l ∧
    ∃ z, PinAt (S.inUnits O one_pos) B ε s i x y z
  refine Sparse.steps flag (Nat.lt_succ_self (choices m n)) ?_ ?_
  · intro x y g r
    obtain ⟨i,u,z,h⟩ := cover x y g r
    have d := h.near
    rw [Bundle.translated_foot,← dist_eq_norm] at d
    obtain ⟨l,w⟩ := seen _ h.hit.mem _ h.mem d h.small
    exact ⟨l,i,u,w,z,h⟩
  intro l r
  let T := (S.within (W l) (sub₀ l)).inUnits O one_pos
  have p := (v.plan _ (sub₀ l) (.inl (ok l))).shift O
  let G := fun x y => F x y ∧ ∀ k, flag l (r k) x y
  have full (x y) (a : G x y) (j) : ∃ i ∈ U (r j), ∃ z, PinAt T B ε s i x y z := by
    obtain ⟨i,u,w,z,h⟩ := a.2 j
    exact ⟨i,u,z,⟨w,h.hit.left,h.hit.right,h.hit.ne⟩,h.first,h.near,h.off,h.small⟩
  refine Stations.extract (m:=Stations.span n) (f:=fee n f) (S:=T) (U ∘ r) full ?_
  intro r' H A u₀ v₀ d col
  refine d.outer p ?_ test q
  intro i j lt x y z l e h
  exact gap (r.strictMono (r'.strictMono lt)) _ (col _ e) _ (col _ h)

end Layout

end
end Voronoi.Local
