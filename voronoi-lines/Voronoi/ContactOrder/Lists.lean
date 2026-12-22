import Voronoi.ContactOrder.Marks
import Voronoi.ContactOrder.Motion
import Voronoi.ContactOrder.Grid

/-!
# Core and later witnesses on each edge
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j l : Finset S.label} {x y : S.label}
variable {b n k q L C h m : ℕ} {R K ε s t d r u v : ℝ}

open Endpoint Timeline

abbrev Vertex (S : Sample R3 χ) := Tag S.label (Time S)
abbrev Edge (S : Sample R3 χ) := Vertex S × Vertex S
def site {S : Sample R3 χ} (e : Edge S) (a : Bool) : S.label := (side a e).1

def visits {S : Sample R3 χ} (e : Edge S) (i : Finset S.label) :=
  S.Hit i e.1.1 e.2.1

variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool}

theorem visits.direct (v : visits e i) (a : Bool) : S.Hit i (site e a) (site e (!a)) := by
  cases a
  · exact v
  · exact Sample.Hit.symm v

theorem visits.mem (v : visits e i) : i ∈ S.M := (v.direct false).mem
theorem visits.inc (v : visits e i) (a : Bool) : site e a ∈ i := (v.direct a).left

structure ListData (S : Sample R3 χ) (b : ℕ) (K : ℝ) where
  A : Annuli b K
  base : Edge S → Finset S.label
  next : Edge S → Fin b → Finset S.label

namespace ListData
variable (P : ListData S b K)

def Q (e : Edge S) (a : Bool) := S.Q (P.base e) (site e a)
def N (e : Edge S) (a : Bool) := normal S (P.base e) (site e a)
def V (e : Edge S) (k : Fin b) (a : Bool) := move S (P.base e) (P.next e k) (site e a)
def D (e : Edge S) := ‖P.Q e true-P.Q e false‖
def Y (e : Edge S) := S.X (P.base e)
def X (e : Edge S) (k : Fin b) := S.X (P.next e k)
def r0 (e : Edge S) := S.r (P.base e)
def r1 (e : Edge S) (k : Fin b) := S.r (P.next e k)

structure Valid (H : Finset (Edge S)) (L : ℕ) : Prop where
  band : band S
  copies : Copies H L
  core : ∀ e ∈ H, visits e (P.base e)
  outer : ∀ e ∈ H, ∀ k, visits e (P.next e k)
  adjacent : ∀ a : Bool, ∀ e ∈ H, ∀ w ∈ H, side a e = side a w →
    dist (point S (site e a) (P.base e)) (point S (site w a) (P.base w)) ≤ P.A.core
  length : ∀ e ∈ H, ∀ k a, ‖P.V e k a‖ ∈ Set.Icc (P.A.lo k) (P.A.hi k)

def pick (f : Fin m ↪o Fin b) : ListData S m K where
  base := P.base
  next := fun z k => P.next z (f k)
  A := ⟨P.A.core,P.A.lo ∘ f,P.A.hi ∘ f,P.A.core_pos,
    fun k => P.A.lo_pos (f k),fun k => P.A.valid (f k),
    fun k => P.A.near (f k),fun _ _ lt => P.A.gaps (f.strictMono lt)⟩

namespace Valid
variable {P}

theorem pick (u : P.Valid H L) (f : Fin m ↪o Fin b) : (P.pick f).Valid H L :=
  ⟨u.band,u.copies,u.core,fun z h k => u.outer z h (f k),u.adjacent,
    fun z h k => u.length z h (f k)⟩

theorem sub (u : P.Valid H L) (s : F ⊆ H) : P.Valid F L :=
  ⟨u.band,fewer u.copies s,fun _ h => u.core _ (s h),fun _ h => u.outer _ (s h),
    fun a _ h _ g => u.adjacent a _ (s h) _ (s g),fun _ h => u.length _ (s h)⟩

end Valid
end ListData

end
end Voronoi.ContactOrder
