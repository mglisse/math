import Voronoi.Depot.Third

/-!
# Using a record from a larger observation of the short pair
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

/-- For a short list at t and a long interval ending at or below p,
keep either the beginning itself or its direction through t. -/
theorem via (z : Ends I (w ∘ p) e (key I e s p) n D)
    (tree : Tree γ F) (ord : Traversal w) (listed : ∀ i ∈ I, p i ≤ s i)
    (below : ∀ i ∈ I, s i ≤ r i) (g : Reaches I e p r t f)
    (top : ∀ i ∈ I, t i ≤ p i) :
    Supply I e t p (Third z f) (2*(n+n)) D := by
  have lane := along tree ord listed e
  apply give _ (fun g => z.out (w g)) (tips_size z) (fun v => z.degree _)
  intro i m
  have send (h : Third z f i) :=
    across (q:=t) (s:=p) z ord m (reach z tree ord listed below g m h).2
      (reach z tree ord listed below g m h).1 (finishes z lane m)
  refine ⟨_,left z m,?_,send⟩
  rcases (tree.chain (top i m) (begins z lane m)) with l|l
  · exact .inl ⟨l,begins z lane m⟩
  rcases l.eq_or_lt with a|a
  · exact .inl ⟨a.ge,begins z lane m⟩
  have b : w (p (z.start i)) < w (t i) := (ord.mono a.le).lt_of_ne
    (fun u => a.ne (comparable ord a.le u.ge))
  exact .inr (across z ord m (b.trans_le (ord.mono ((top _ m).trans
    (finishes z lane m)))) l (finishes z lane m))

variable {a₀ : Bool → ι → γ}

def Lists (I : Finset ι) (a : Trio ι α) (w : γ → τ) (p : ι → γ)
    (s : Bool → ι → γ) (n D : ℕ) :=
  ∀ c, Nonempty (Ends I (w ∘ p) (a.long c) (key I (a.long c) (s c) p) n D)

theorem covered (tree : Tree γ F) (ord : Traversal w)
    (valid : a.Valid I) (lists : Lists I a w p a₀ n D)
    (listed : ∀ c, ∀ i ∈ I, p i ≤ a₀ c i)
    (below : ∀ c, ∀ i ∈ I, a₀ c i ≤ r i)
    (top : ∀ i ∈ I, t i ≤ p i)
    (later : ∀ c, Reaches I (a.long c) p r t f)
    (single : ∀ c, ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I →
      a.long c i = a.long c j → p i = p j → f i = f j)
    (point : units I a.short t ≤ K) (bands : units I a.short f ≤ N)
    (local₀ : a.Local I f L) :
    I.card ≤ (K + 2*(n+n) + 2*(n+n))*(3*(0+D+D)) + (N+n*2+n*2)*L := by
  let z := fun c => Classical.choice (lists c)
  have short := stored (fun i m => ⟨le_rfl,top i m⟩) a.short
  have long (c) := via (z c) tree ord (listed c) (below c) (later c) top
  obtain ⟨J,s,b,g⟩ := thin valid (fun _ _ => fun _ _ h g => tree.chain h g) top
    (short.mono Subset.rfl (A:=fun _ => False) (fun _ _ => id) point le_rfl)
    (long false) (long true)
  have bound (c) := two (f:=f) (z c) ord (along tree ord (listed c) (a.long c)) s
  have pay : a.cost J f ≤ N+n*2+n*2 :=
    Nat.add_le_add (Nat.add_le_add ((units_sub s _ _).trans bands)
      (bound false (fun _ m => (g _ m).2.1) (single false)))
      (bound true (fun _ m => (g _ m).2.2) (single true))
  exact b.trans (Nat.add_le_add_left ((local₀.sub s).count.trans
    (Nat.mul_le_mul_right L pay)) _)

end
end Voronoi.Depot
