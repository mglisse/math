import Voronoi.Needle.Long

/-!
# Keeping the roles consistent across different triples
-/

namespace Voronoi.Needle

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
variable {depth₀ : ℕ} {Λ : (ℕ → ℕ) → Prop} [Guard.Tally depth₀ Λ]
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Powers Tickets
variable {R₀ : Trio (Finset S.label) S.label}

def pattern (S : Sample R3 χ) (R : Trio (Finset S.label) S.label)
    (i : Finset S.label) := (S.color (R.x i),S.color (R.y i),S.color (R.z i))

/-- The input for the remaining construction. The scale parameters
are a equal to h/d and t equal to d/a in the geometric proof. -/
structure Data (S : Sample R3 χ) (c J A K : ℝ) (n : ℕ) (a t : Finset S.label → ℝ)
    (R : Trio (Finset S.label) S.label) : Prop where
  group : Group S c J a t
  cap : ∃ U, Travel.Cap S U
  high : ∀ i ∈ S.M, A*a i ≤ 1
  hard : Hard n K S
  roles : Roles S a n K R
  same : ∀ i ∈ S.M, ∀ j ∈ S.M, pattern S R i = pattern S R j

theorem Data.sub (u : Data S c J A K n a t R₀) (j : I ⊆ S.M) :
    Data (S.within I j) c J A K n a t R₀ := by
  obtain ⟨U,h⟩ := u.cap
  exact ⟨u.group.sub j,⟨U,h.unit,fun _ m => h.near _ (j m)⟩,fun _ m => u.high _ (j m),
    u.hard.sub j,u.roles.sub j,fun _ m _ b => u.same _ (j m) _ (j b)⟩

theorem Data.routes (u : Data S c J A K n a t R₀) : Tilted.Routes S a t :=
  ⟨u.group.toMeasurements,fun _ m => u.roles.three m,fun i m =>
    ⟨_,_,(u.roles.short i m).hit,(u.roles.short i m).short⟩⟩

theorem size (S : Sample R3 χ) : S.M.card ≤ 2^levels S.n :=
  S.size.trans (levels_large S.n).le

def Input (c J A K : ℝ) (n : ℕ) (S : Sample R3 χ) := ∃ a t R, Data S c J A K n a t R

include depth₀ in
theorem patterns (sm : c ≤ 1/2) (pk : 2 ≤ K) (z : Guard.Bound (χ:=χ) (Input c J A K n) Λ) :
    Guard.Bound (χ:=χ) (Last n K c J A) Λ := by
  refine z.fixed 64 ?_
  rintro S ⟨⟨d,a,t,U,g,b,l⟩,h⟩
  obtain ⟨R,v⟩ := roles h g sm pk
  let k := pattern S R
  refine ⟨_,k,(card_le_univ _).trans ?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin]
    have s : S.k + 2 ≤ 4 := Nat.add_le_add_right S.small 2
    exact (Nat.mul_le_mul s (Nat.mul_le_mul s s)).trans (by decide)
  intro i _
  have j : (S.piece k i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  exact ⟨a,t,R,g.sub j,⟨U,b.unit,fun _ m => b.near _ (j m)⟩,
    fun _ m => l _ (j m),h.sub j,v.sub j,fun _ x _ y =>
      (mem_fiber.mp x).2.trans (mem_fiber.mp y).2.symm⟩

theorem sufficient (V : Motion χ)
    (pv : Agreement.Bound depth₀ (V.price V.need)) (pz : Agreement.Bound depth₀ P.labels)
    (p : Rising.Units P c ε η J 1)
    (a : 0 < A) (k : 2 ≤ K) (l : 1 ≤ n) (b : Selected (χ:=χ) depth₀ (Input c J A K n)) :
    Guard.Bound (χ:=χ) Needle.Three (Once.Cost depth₀) :=
  reduce V pv pz p a (by linarith only [k] : 1 ≤ K) l
    (patterns (depth₀:=depth₀) (by linarith only [p.narrow]) k b.bound)

end
end Voronoi.Needle
