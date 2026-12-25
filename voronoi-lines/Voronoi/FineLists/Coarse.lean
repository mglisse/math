import Voronoi.Fine.Acquire
import Voronoi.Depot.Remove
import Voronoi.PairLists.Initial

/-!
# Getting coarse records from local path and node tests
-/

namespace Voronoi.FineLists

open Finset Depot Timeline Tickets Branches Lanes
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p q r s : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {f : ι → β} {w w' : γ → τ} {a : Trio ι α}
variable {b n D K L h m F N : ℕ}

variable [PartialOrder γ] [LinearOrder τ] [Fintype α]
variable {P : ι → Prop} {d : ι → γ} {tag : Bool → ι → κ}
variable {U : Finset ι} {G : ι → Prop} {A : Bool → ι → γ}
variable {t : ι → γ} {C : ι → ι → Prop} {a₀ : Bool → ι → γ}
variable {R : ι → ι → Prop} {B : ℕ}
open Fine (map_record shortCost transform served split restricted fee Ready expense before)

variable [Fintype γ]

theorem remove [LinearOrder δ] (tree : Tree γ F) (ord : Traversal w)
    (valid : a.Valid I) (entry : PairLists.Stock I a w p r a₀ h K N)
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

variable [Nonempty γ]

theorem wide_offer (tree : Tree γ F) (ord : Walks w w')
    (start : File I q d e w w' K N) (size : I.card ≤ 2^h)
    (lo : ∀ i ∈ I, q i ≤ d i) (sub : J ⊆ I)
    (upper : ∀ i ∈ J, t i ≤ start.cell i) (top : ∀ i ∈ J, t i ≤ q i)
    (test : PairLists.PathTest I t q d e w w' h F N) :
    Supply J e t q (fun _ => False) (2*(2*K*N)+K) (N+N+0) := by
  let L := J.filter (fun i => q i ≤ start.cell i)
  have s : L ⊆ J := filter_subset _ _
  have g := s.trans sub
  have v := (test.sub g).lower (fun i m => start.last lo (g m))
  obtain ⟨f⟩ := v.get tree ord ((card_le_card g).trans size) (fun i m => top _ (s m))
    (fun i m => (mem_filter.mp m).2) ((units_sub g _ _).trans start.size)
  apply complete (f.offer ord fun i m => top _ (s m))
    ((units_sub sub _ _).trans start.size)
  exact fun i m z => ⟨upper _ m,start.higher (sub m) (fun k => z (mem_filter.mpr ⟨m,k⟩))⟩

/-- Lanes for the short pairs can start below the finer node or
above it. In either case we can obtain both coarse nodes. -/
theorem obtain_coarse (tree : Tree γ F) (ord : Walks w w')
    (valid : a.Valid I) (entry : PairLists.Stock I a w p r a₀ h K N)
    (start : File I q d a.short w w' K N)
    (top : ∀ i ∈ I, t i ≤ p i) (hi : ∀ i ∈ I, p i ≤ q i) (lo : ∀ i ∈ I, q i ≤ d i)
    (inside : ∀ c, ∀ i ∈ I, a₀ c i ≤ d i)
    (g : ∀ c, Stretch I (a.long c) t p q r)
    (test : PairLists.PathTest I t q d a.short w w' h F N) :
    ∃ J ⊆ I, I.card ≤ K*initial N + J.card ∧ (∀ i ∈ J, p i ≤ start.cell i) ∧
      (∀ c, units J (a.long c) p ≤ K*volume N) := by
  obtain ⟨U,s,z,f⟩ := start_inside tree ord valid start hi lo entry.actual entry.listed inside
  have v := entry.sub s
  have u := wide_offer tree ord start entry.size lo s
    (fun i m => (top _ (s m)).trans (f _ m)) (fun i m => (top _ (s m)).trans (hi _ (s m))) test
  obtain ⟨J,y,b,_,price⟩ := coarse tree ord.left (valid.sub s)
    (v.tables tree ord.left) v.listed v.below (fun i m => top _ (s m))
    (fun i m => hi _ (s m)) (fun c => (g c).sub s) u
  refine ⟨J,y.trans s,(z.trans (Nat.add_le_add_left b _)).trans_eq (by unfold initial; ring),
    fun _ m => f _ (y m),fun c => (price c).trans ?_⟩
  rw [volume,mul_add,mul_one]
  exact (le_of_eq (by ring)).trans (Nat.le_add_right _ _)

end
end Voronoi.FineLists
