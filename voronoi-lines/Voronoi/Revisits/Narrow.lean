import Voronoi.Revisits.Given

/-!
# Obtaining the narrower path in the large H case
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
variable [PartialOrder γ] [LinearOrder τ]
variable [Nonempty γ] [Fintype γ] [Fintype α]

/-- For a short record too high for the narrower path, use its
direction at the coarse cell recorded on the opposite pair. -/
theorem acquire (tree : Tree γ F) (ord : Walks w w')
    (z : Ready I a p q d s G f h K N)
    (top : ∀ i ∈ I, t i ≤ p i) (test : PathTest I t p d a.short w w' h F N) :
    ∃ J ⊆ I, I.card ≤ K*((2*(2*N)+1+1)*(3*(N+N))) + J.card ∧
      Given J a p t (fun _ => ()) (2*K+3*(2*K*N)) := by
  have low (i) (m : i ∈ I) := (z.above i m).trans (z.low i m)
  obtain ⟨l⟩ := (test.lower z.last).get tree ord z.size top low z.short
  have serve (c) := (stored (u₀:=p) (fun i m => ⟨top i m,le_rfl⟩) (a.long c)).mono
    Subset.rfl (A:=fun _ => False) (fun _ _ => id) (z.long c) le_rfl
  obtain ⟨J,u,b,g⟩ := thin z.ok (fun _ _ => fun _ _ x y => tree.chain x y)
    top (l.offer ord top) (serve false) (serve true)
  have C := z.sub u
  exact ⟨J,u,b.trans_eq (by ring),both tree ord.left C.long
    (fun _ m => not_not.mp (g _ m).1) (fun _ m => l.last top (u m))
    (fun _ m => low _ (u m)) ((units_sub u _ _).trans l.size) C.short⟩

/-- The two geometric conclusions of the return calculation.
The path test needs the absence of returns only on its own input. -/
structure Large (I : Finset ι) (a : Trio ι α) (t p d : ι → γ) (w w' : γ → τ)
    (G : ι → Prop) (f : ι → β) (R : ι → ι → Prop) (h F N : ℕ) : Prop where
  top : ∀ i ∈ I, t i ≤ p i
  here : Localized I a.short f R
  turn : ∀ j ∈ I, Comes I R j → G j
  path : ∀ J ⊆ I, Free J R → PathTest J t p d a.short w w' h F N

omit [Fintype γ] [Nonempty γ] in
theorem Large.sub (u : Large I a t p d w w' G f R h F N) (s : J ⊆ I) :
    Large J a t p d w w' G f R h F N :=
  ⟨fun _ m => u.top _ (s m),fun _ m _ n => u.here (s m) (s n),
    fun _ m ⟨i,n,g⟩ => u.turn _ (s m) ⟨i,s n,g⟩,fun _ l => u.path _ (l.trans s)⟩

def narrow (N m : ℕ) := (2*(2*N)+1+1)*(3*(N+N)) + (2+3*(2*N))*m

theorem narrow_small {u v : ℕ → ℕ} (a : Repetition.Small u) (b : Repetition.Small v) :
    Repetition.Small (fun h => narrow (u h) (v h)) := by
  have x := (Repetition.Small.const 2).mul a
  exact (((((Repetition.Small.const 2).mul x).add (.const 1)).add (.const 1)).mul
    ((Repetition.Small.const 3).mul (a.add a))).add
      (((Repetition.Small.const 2).add ((Repetition.Small.const 3).mul x)).mul b)

theorem large (tree : Tree γ F) (ord : Walks w w') (z : Ready I a p q d s G f h K N)
    (u : Large I a t p d w w' G f R h F N)
    (end₀ : ∀ J ⊆ I, ∀ L, Given J a p t (fun _ => ()) L → J.card ≤ L*m) :
    I.card ≤ K*charge N (narrow N m) := by
  have count (J) (j : J ⊆ I) (y : Free J R) : J.card ≤ K*narrow N m := by
    obtain ⟨L,l,c,b⟩ := acquire tree ord (z.sub j) (u.sub j).top (u.path J j y)
    exact (c.trans (Nat.add_le_add_left (end₀ _ (l.trans j) _ b) _)).trans_eq
      (by unfold narrow; ring)
  obtain ⟨J,j,b,_,g⟩ := returning z u.here count
  have empty : J = ∅ := eq_empty_iff_forall_notMem.mpr
    fun i y => (g i y).2 (u.turn _ (j y) (g i y).1)
  simpa only [empty,card_empty,add_zero] using b

end
end Voronoi.Revisits
