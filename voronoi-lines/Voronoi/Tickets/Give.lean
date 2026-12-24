import Voronoi.Tickets.Supply

/-!
# Providing records and directed lists on a prescribed path
-/

namespace Voronoi.Tickets

open Finset Timeline Repetition Runs
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p : ι → τ} {e : ι → α × α} {k : ι → κ}
variable {f : ι → β} {g : ι → γ} {w : ι → δ}
variable {b n D K L h m : ℕ}

variable [PartialOrder τ] {R W : Book α τ} {l t s : τ} {x y z : α} {S : Finset α}
variable {a : Trio ι α} {c : Bool} {q : ι → τ}

variable {P : ι → Prop} {u₀ : ι → τ}

def Send (out : τ → α → Finset α) (s l t : τ) (e : α × α) : Prop :=
  s ≤ l ∧ ∃ d, ∀ u, s ≤ u → u ≤ t → (flip d e).2 ∈ out u (flip d e).1

def Entry (out : τ → α → Finset α) (s l t : τ) (e : α × α) : Prop :=
  (l ≤ s ∧ s ≤ t) ∨ Send out s l t e

/-- A collection of entries in a common table, possibly larger
than the marks under consideration. -/
theorem give (H : Finset ((α × α) × τ))
    (out : τ → α → Finset α) (size : H.card ≤ n)
    (degree : ∀ t x, (out t x).card ≤ D)
    (take : ∀ i ∈ I, ∃ s, (e i,s) ∈ H ∧ Entry out s (p i) (q i) (e i) ∧
      (P i → Send out s (p i) (q i) (e i))) :
    Supply I e p q P (2*n) D := by
  let f := fun a : ((α × α) × τ) × Bool => (a.1.2,flip a.2 a.1.1)
  let R : Book α τ := ⟨(H ×ˢ univ).image f,out⟩
  have b : R.rows.card ≤ 2*n :=
    card_image_le.trans (by simp; rw [mul_comm]; gcongr)
  refine ⟨R,b,degree,?_⟩
  intro i m
  obtain ⟨s,w,z,g⟩ := take i m
  have saved (d) : (s,flip d (e i)) ∈ R.rows :=
    mem_image.mpr ⟨((e i,s),d),mem_product.mpr ⟨w,mem_univ _⟩,rfl⟩
  have use₀ (h : Send out s (p i) (q i) (e i)) :
      Active R (p i) (q i) (e i).1 (e i).2 := by
    obtain ⟨l,d,v⟩ := h
    refine ⟨_,saved d,?_,l,v⟩
    cases d
    · exact .inl ⟨rfl,rfl⟩
    exact .inr ⟨rfl,rfl⟩
  refine ⟨?_,fun h => use₀ (g h)⟩
  rcases z with h|h
  · exact .inl ⟨_,saved false,.inl ⟨rfl,rfl⟩,h⟩
  exact .inr (use₀ h)

/-- All marks have a record in the segment. -/
theorem stored (pos : ∀ i ∈ I, p i ≤ u₀ i ∧ u₀ i ≤ q i) (e : ι → α × α) :
    Supply I e p q (fun _ => False) (units I e u₀) 0 := by
  let H := I.image fun i => (u₀ i,e i)
  have size : H.card ≤ units I e u₀ :=
    Knows.card (fun _ _ _ _ h => congrArg Prod.swap h)
  refine ⟨⟨H,fun _ _ => ∅⟩,size,fun _ _ => le_rfl,?_⟩
  exact fun i m => ⟨.inl ⟨(u₀ i,e i),mem_image_of_mem (fun j => (u₀ j,e j)) m,
    .inl ⟨rfl,rfl⟩,pos _ m⟩,False.elim⟩

theorem at_point (I : Finset ι) (p : ι → τ) (e : ι → α × α) :
    Supply I e p p (fun _ => False) (units I e p) 0 :=
  stored (fun _ _ => ⟨le_rfl,le_rfl⟩) e

section
variable {δ : Type} [LinearOrder δ] {t₀ : ι → δ}

theorem point {R₀ : Book α δ} {s₀ : δ} (h : R₀.offers s₀ x y) :
    Access R₀ s₀ s₀ x y := by
  obtain ⟨a,u,w⟩ := h
  obtain ⟨m,z⟩ := mem_filter.mp u
  exact z.elim (fun q => .inl ⟨a,m,w,q.ge,q.le⟩) (fun d => .inr ⟨a,m,w,d⟩)

theorem direct [Fintype α] (size : I.card ≤ 2^h) (q₀ : 0 < b)
    (one : Unique I t₀ e k b) (test : Recurs I t₀ e k b D) :
    Supply I e t₀ t₀ (fun _ => False) (cells b h * units I e k) (load b h D) := by
  obtain ⟨R,z,d,u⟩ := calendar size q₀ one test
  exact ⟨R,z,d,fun i m => ⟨point (u i m),False.elim⟩⟩

theorem linear (t : δ) : ChainAt t := fun _ _ _ _ => le_total _ _

end

end
end Voronoi.Tickets
