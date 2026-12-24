import Voronoi.Fine.Acquire

/-!
# One representative of each short pair and band
-/

namespace Voronoi.Revisits

open Fine Depot Finset Timeline Tickets Branches Lanes
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p q r s : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {f : ι → β} {w w' : γ → τ} {a : Trio ι α}
variable {b n D K L h m F N : ℕ}
variable {R : ι → ι → Prop} {G : ι → Prop} {d t : ι → γ}

/-- The order on the two arguments belongs to the definition of the
return. The second mark is the one which will be counted. -/
def Localized (I : Finset ι) (e : ι → α × α) (f : ι → β) (R : ι → ι → Prop) :=
  ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → R i j → e i = e j ∧ f i = f j ∧ i ≠ j

def Free (I : Finset ι) (R : ι → ι → Prop) :=
  ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → ¬ R i j

theorem Free.sub (u : Free I R) (s : J ⊆ I) : Free J R :=
  fun _ m _ n => u (s m) (s n)

theorem representatives (u : Localized I e f R) :
    ∃ J ⊆ I, Free J R ∧ units I e f ≤ J.card := by
  let g (i) := (e i,f i)
  obtain ⟨pick,kn,good⟩ := Tickets.first I g (fun _ => (0 : ℕ))
  have eq (i) (m : i ∈ I) : g (pick i) = g i := (good i m).2.1
  refine ⟨I.image pick,?_,?_,store (f:=pick) ?_⟩
  · intro j n
    obtain ⟨i,m,rfl⟩ := mem_image.mp n
    exact (good i m).1
  · intro i m j n h
    obtain ⟨x,l,rfl⟩ := mem_image.mp m
    obtain ⟨y,r,rfl⟩ := mem_image.mp n
    obtain ⟨a,b,c⟩ := u (good _ l).1 (good _ r).1 h
    exact c (kn l r ((eq _ l).symm.trans ((Prod.ext a b).trans (eq _ r))))
  intro i m j n h
  exact (eq _ m).symm.trans ((congrArg g h).trans (eq _ n))

def Comes (I : Finset ι) (R : ι → ι → Prop) (j : ι) := ∃ i ∈ I, R i j

def charge (N m : ℕ) := m + 3*(1+m)*fee N

theorem charge_small {u v : ℕ → ℕ} (a : Repetition.Small u) (b : Repetition.Small v) :
    Repetition.Small (fun h => charge (u h) (v h)) :=
  b.add (((Repetition.Small.const 3).mul ((Repetition.Small.const 1).add b)).mul (fee_small a))

variable [PartialOrder γ]

/-- First count the representatives, then the marks with no return.
The second pass can use witnesses outside the remaining family. -/
theorem returning (z : Ready I a p q d s G f h K N) (u : Localized I a.short f R)
    (free : ∀ J ⊆ I, Free J R → J.card ≤ K*m) :
    ∃ J ⊆ I, I.card ≤ K*charge N m + J.card ∧ units J a.short f ≤ K*m ∧
      ∀ j ∈ J, Comes I R j ∧ ¬ G j := by
  obtain ⟨L,l,y,count⟩ := representatives u
  have bands := count.trans (free L l y)
  let A := I.filter (Comes I R)
  let J := A.filter (fun i => ¬ G i)
  have x : A ⊆ I := filter_subset _ _
  have s₀ : J ⊆ A := filter_subset _ _
  refine ⟨J,s₀.trans x,?_,(units_sub (s₀.trans x) _ _).trans bands,
    fun j t => ⟨(mem_filter.mp (s₀ t)).2,(mem_filter.mp t).2⟩⟩
  have a₀ : I.card ≤ A.card + K*m := by
    apply Fine.split (Comes I R)
    · exact fun _ t h => card_le_card (fun i v => mem_filter.mpr ⟨t v,h i v⟩)
    exact fun L t h => free _ t fun i e j r m => h _ r ⟨i,t e,m⟩
  have b : A.card ≤ K*(3*(1+m)*fee N) + J.card := by
    apply Fine.split G
    · exact fun _ t y => z.useWitness _ (t.trans x) y m
        ((units_sub (t.trans x) _ _).trans bands)
    exact fun _ t h => card_le_card (fun i v => mem_filter.mpr ⟨t v,h i v⟩)
  rw [charge,mul_add]
  omega

end
end Voronoi.Revisits
