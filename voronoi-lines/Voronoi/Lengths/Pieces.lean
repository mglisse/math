import Voronoi.Lengths.Colors

/-!
# Partitioning by the two scales and the four signs
-/

namespace Voronoi.Lengths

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
open Powers
variable {f : Frame R3} {o o' o₁ o₂ : Bool} {π : ℕ → ℕ}

abbrev Tag (n : ℕ) := Fin (period (exponent n)) × Fin 41 × Bool × Bool × Bool × Bool

def tags (n : ℕ) := period (exponent n)*656

theorem classes (p : Residual S a t n c J) :
    ∃ (β : Type) (z : Finset S.label → β), (S.M.image z).card ≤ tags n ∧
      ∀ i ∈ S.M, Accounts.Ready (S.piece z i) c J (exponent n) := by
  haveI : Nonempty S.label := Fintype.card_pos_iff.mp S.positive
  obtain ⟨f,cap⟩ := Stations.caps p.group.dir p.group.cap p.small
  choose! b range using fun i mi => p.range (i:=i) mi
  choose! x y z h using fun i mi => roles (i:=i) mi (p.rule _ mi).1 (p.bad _ mi)
  choose! o o' v using fun i mi => p.entry (h i mi) (range i mi) cap
  choose! u u' w using fun i mi => p.entry (h i mi).flip (range i mi) cap
  let tag (i : Finset S.label) : Tag n :=
    (color (exponent n) (b i),Dyadic.color 40 (S.r i),o i,o' i,u i,u' i)
  refine ⟨_,tag,(card_le_univ _).trans ?_,?_⟩
  · simp only [Tag,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,tags]
    norm_num
  intro i _
  let T := S.piece tag i
  have sub : T.M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have eq (j) (mj : j ∈ T.M) : tag j = tag i := (mem_fiber.mp mj).2
  have same (j) (mj : j ∈ T.M) (k) (mk : k ∈ T.M) : tag j = tag k :=
    (eq j mj).trans (eq k mk).symm
  have group : Group T c J a t := p.group.sub sub
  refine ⟨a,t,(fun j => b j.val),(fun j => x j.val),(fun j => y j.val),(fun j => z j.val),
    f,o i,o' i,u i,u' i,(fun m => ceiling m^2),
    ⟨sub_routes sub p.routes,bands (S:=T) (b:=b) (fun _ mj => range _ (sub mj))
      (fun j mj k mk => congrArg Prod.fst (same j mj k mk)) group.toMeasurements,
      fun j => (range _ (sub j.property)).low,times (S:=T) ?_,?_,?_⟩,group,?_⟩
  · exact fun j mj k mk => congrArg (fun v => v.2.1) (same j mj k mk)
  · intro j
    have e := eq j.val j.property
    simp only [tag,Prod.mk.injEq] at e
    have g := v _ (sub j.property)
    rw [e.2.2.1,e.2.2.2.1] at g
    exact sub_entry sub g j.property
  · intro j
    have e := eq j.val j.property
    simp only [tag,Prod.mk.injEq] at e
    have g := w _ (sub j.property)
    rw [e.2.2.2.2.1,e.2.2.2.2.2] at g
    exact sub_entry sub g j.property
  intro j
  have l := range _ (sub j.property)
  exact ⟨sq_nonneg _,l.low,l.top⟩

end
end Voronoi.Lengths
