import Voronoi.Breadth.Widen

/-!
# Pairing the steps of the test graph in their common order
-/

namespace Voronoi.Breadth

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {tag : Keys S n} {val : Value S} {z z' : S.label}
open Ribbon (Edges Rows)
variable {m₀ L₀ D₀ : ℕ}

structure Steps (S : Sample R3 χ) (c ε η J s : ℝ) (w : Finset S.label → ℝ)
    (F : S.label → S.label → Prop) (n : ℕ) where
  setup : Setup c ε η J
  dir : Aligned S c
  cap : Common S c
  size : ∀ i ∈ S.M, S.d i ≤ w i
  row : Rows S F n
  which : Fin n → Edges S F → S.label
  t : Fin n → Edges S F → ℝ
  pin : ∀ r e, Pin S ε s (w (row r e)) (row r e) e.val.1 e.val.2 (which r e)
  order : ∀ ⦃r r'⦄, r < r' → ∀ e f,
    Swing c (w (row r e)) (S.r (row r e))
      (normal S (row r e) (which r e)) (normal S (row r' f) (which r' f)) (t r e) (t r' f)
  same : ∀ ⦃r r'⦄, r < r' → ∀ e,
    Clearance c s (S.r (row r e)) (S.r (row r' e))
      (normal S (row r e) (which r e)) (normal S (row r' e) (which r' e))

namespace Steps
variable (d₀ : Steps S c ε η J s w F (n*2+1))

abbrev pair (r : Fin n) (k : Fin 2) := Ribbon.index n 1 r k

def block (r : Fin n) : Finset ℝ :=
  univ.image fun a : Fin 2 × Edges S F => d₀.t (pair r a.1) a.2

theorem mem (r : Fin n) (k : Fin 2) (e : Edges S F) :
    d₀.t (pair r k) e ∈ d₀.block r :=
  mem_image.mpr ⟨(k,e),mem_univ _,rfl⟩

theorem down (e₀ : Edges S F) : Down univ d₀.block := by
  refine ⟨fun i _ => ⟨_,d₀.mem i 0 e₀⟩,?_⟩
  intro i _ j _ lt x hx y hy
  obtain ⟨⟨k,e⟩,_,rfl⟩ := mem_image.mp hx
  obtain ⟨⟨l,f⟩,_,rfl⟩ := mem_image.mp hy
  have g : pair i k < pair j l := Ribbon.later lt _ _
  have p := (d₀.pin (pair i k) e).hit.mem
  exact (d₀.order g e f).strict d₀.setup.pos (S.positive_r _ p)
    ((S.positive_d _ p).trans_le (d₀.size _ p))

theorem inside (r : Fin n) : pair r 0 < pair r 1 := (Ribbon.same r) (by decide)

def axis (r : Fin n) (f : Edges S F) :=
  normal S (d₀.row (pair r 1) f) (d₀.which (pair r 1) f)

theorem unit (r : Fin n) (f : Edges S F) : ‖d₀.axis r f‖ = 1 :=
  norm_normal (d₀.pin _ _).hit.mem (d₀.pin _ _).mem

open Polar

theorem witness (g : WideGap c κ K) (high : 100*c ≤ δ)
    {r b : Fin n} {o : ℝ} (f : Edges S F)
    (inn : ∀ a ∈ d₀.block b, dist a o ≤ ρ)
    (pr : 0 < ρ) (jump : K*ρ ≤ L)
    (out : ∀ a ∈ d₀.block r, dist a o ∈ Set.Icc L H)
    (e : Edges S F) :
    Witness S (d₀.axis b f) δ (d₀.row (pair r 0) e) e.val.1 e.val.2 ∧
    L ≤ 20*β S (d₀.axis b f) (d₀.row (pair r 0) e) ∧
    c*β S (d₀.axis b f) (d₀.row (pair r 0) e) ≤ 8*H := by
  have l := d₀.pin (pair b 0) e
  have u := d₀.pin (pair b 1) f
  have a := d₀.pin (pair r 0) e
  have order := d₀.order (inside b) e f
  refine a.seen (A:=w (d₀.row (pair b 1) f)) (R:=S.r (d₀.row (pair b 1) f)) d₀.setup d₀.dir high (d₀.unit b f)
    ((S.positive_d _ a.hit.mem).trans_le (d₀.size _ a.hit.mem)) l
    (d₀.size _ l.hit.mem) order (d₀.cap _ a.hit.mem _ a.mem _ u.hit.mem _ u.mem)
    g (inn _ (d₀.mem b 0 e)) (inn _ (d₀.mem b 1 f)) pr jump (out _ (d₀.mem r 0 e)) ?_
  rcases le_or_gt r b with h|h
  · have t : pair r 0 < pair b 1 := by
      rcases h.eq_or_lt with rfl|v
      · exact inside _
      exact Ribbon.later v _ _
    exact .inl (d₀.order t e f)
  have t : pair b 1 < pair r 0 := Ribbon.later h _ _
  exact .inr ⟨d₀.order t f e,d₀.same ((inside b).trans t) e⟩

end Steps

end
end Voronoi.Breadth
