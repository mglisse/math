import Voronoi.Depot.Greedy

/-!
# A uniform reduction to marks with no covering relation
-/

namespace Voronoi.Depot

open Finset Timeline Tickets Branches Lanes
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p q r s : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {f : ι → β} {w w' : γ → τ} {a : Trio ι α}
variable {b n D K L h m F N : ℕ}

variable [PartialOrder γ] [LinearOrder τ]
variable {z : Ends I (w ∘ p) e k n D} {t : ι → γ}
variable {a₀ : Bool → ι → γ} {P : ι → Prop}
variable {C : ι → ι → Prop} {U : Finset ι}

/-- The extra observation supplies a cell at an intermediate scale.
The remaining two requirements concern only a single long pair. -/
def Larger (I : Finset ι) (a : Trio ι α) (C : ι → ι → Prop)
    (p r : ι → γ) (f : ι → β) (N : ℕ) :=
  (∀ i ∈ I, ∀ j ∈ I, C i j → a.short i = a.short j ∧ f i = f j) ∧
  ∀ J ⊆ I, ∀ u : ι → ι, (∀ i ∈ J, u i ∈ I ∧ C i (u i)) →
    ∃ (t : ι → γ) (H : ι → Finset γ),
      (∀ j ∈ I, (H j).card ≤ N) ∧ (∀ i ∈ J, t i ∈ H (u i)) ∧ (∀ i ∈ J, t i ≤ p i) ∧
      (∀ c, Reaches J (a.long c) p r t f) ∧
      (∀ c, ∀ ⦃i⦄, i ∈ J → ∀ ⦃j⦄, j ∈ J →
        a.long c i = a.long c j → p i = p j → f i = f j)

def extra (N m : ℕ) :=
  (m*N + 2*(N*2+N*2) + 2*(N*2+N*2))*(3*(0+N+N)) +
    (m+(N*2)*2+(N*2)*2)*N + m

theorem extra_small {u v : ℕ → ℕ} (a : Repetition.Small u) (b : Repetition.Small v) :
    Repetition.Small (fun h => extra (u h) (v h)) := by
  have x := a.mul (Repetition.Small.const 2)
  have y := (Repetition.Small.const 2).mul (x.add x)
  have d := x.mul (Repetition.Small.const 2)
  exact ((((b.mul a).add y).add y).mul ((Repetition.Small.const 3).mul (((Repetition.Small.const 0).add a).add a))
    |>.add (((b.add d).add d).mul a)).add b

variable [Fintype γ] [Fintype α] [LinearOrder δ]

theorem remove (tree : Tree γ F) (ord : Traversal w)
    (valid : a.Valid I) (entry : Stock I a w p r a₀ h K N)
    (y : ι → δ) (strict : ∀ i ∈ I, ∀ j ∈ I, C i j → y i < y j)
    (large : Larger I a C p r f N) (local₀ : a.Local I f N)
    (free : ∀ J ⊆ I, Free J C → J.card ≤ K*m) :
    I.card ≤ K*extra N m := by
  obtain ⟨J,s,d,u,b⟩ := cover_choice y strict
  have price := free _ s d
  let V := I \ J
  have sub : V ⊆ I := sdiff_subset
  have law (i) (v : i ∈ V) := large.1 i (sub v) (u i) (s (b _ v).1) (b _ v).2
  obtain ⟨t,H,l,o,p₀,g,f₀⟩ := large.2 V sub u (fun _ z => ⟨s (b _ z).1,(b _ z).2⟩)
  have info := entry.sub sub
  have start := packed u (U:=J) (fun _ z => (b _ z).1)
    (e:=a.short) (fun i z => (law i z).1) H (K:=N) (fun _ z => l _ (s z)) o
  have bands := transferred u (U:=J) (fun _ z => (b _ z).1) law
  have k := covered tree ord (valid.sub sub) (info.tables tree ord)
    info.listed info.below p₀ g f₀ (start.trans (Nat.mul_le_mul_right _ price))
      (bands.trans price) (local₀.sub sub)
  have eq : I.card = V.card + J.card := (card_sdiff_add_card_eq_card s).symm
  exact eq.trans_le ((Nat.add_le_add k price).trans_eq (by unfold extra; ring))

end
end Voronoi.Depot
