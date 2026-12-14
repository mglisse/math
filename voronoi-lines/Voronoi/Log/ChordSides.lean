import Voronoi.Log.Gate

/-!
# Uniqueness on a slice and the endpoint forced by a half-plane
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
namespace Gate

open Set Exponent.Nearest LiftedSlice
open scoped unitInterval RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : α → Site E} {V : Finset α} {s : α → Bool} {i j k l : α}
variable {G : Gate E} {P Q X Y : E} {u v t L H : ℝ} {S : Set E}

theorem radial_unique (c d : Chord S) {O : E} {u v L : ℝ}
    (below : c.value O < L) (low : d.value O < L)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (hc : c.height u = L) (hd : d.height v = L)
    (eq : radial O (c.point u) = radial O (d.point v)) :
    c.point u = d.point v := by
  have cn : c.point u ≠ O := fun e => below.ne (e ▸ (c.exposed u).trans hc)
  have dn : d.point v ≠ O := fun e => low.ne (e ▸ (d.exposed v).trans hd)
  have le := radial_le c below ((c.exposed u).trans hc)
    ((c.supported d hv).trans hd.le) dn eq
  have ge := radial_le d low ((d.exposed v).trans hd)
    ((d.supported c hu).trans hc.le) cn eq.symm
  unfold radial at eq
  rw [le_antisymm le ge] at eq
  have step := congrArg (fun z => ‖c.point u-O‖ • z) eq
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr cn)
  simpa only [smul_smul,mul_inv_cancel₀ hn,one_smul,sub_left_inj] using step

def Above (G : Gate E) (c : Chord S) := c.value G.O ≤ G.low

theorem clear_all (c : Chord S) (a : G.Above c) (h : G.Cuts c.a c.b)
    (side : inner ℝ (G.crossing c.a c.b-G.O) G.f.N ≤ 0)
    (lo : G.low < L) (hc : c.height u = L) : G.Clear (c.point u) := by
  by_cases n : G.dist (c.point u) = 0
  · have ne : c.point u ≠ G.O := fun e =>
      ((show c.value G.O ≤ G.low from a).trans_lt lo).ne (e ▸ (c.exposed _).trans hc)
    refine clear_pole ne ?_
    have eq := h.only n
    rw [← eq]
    exact side
  · exact clear_of n

/-- At a projected intersection in the closed upper half-plane, the
two first endpoints agree. Likewise for the lower half-plane. -/
theorem ends (c d : Chord S)
    (pos : G.Cuts c.a c.b) (other : G.Cuts d.a d.b)
    (low : G.low < L) (a : G.Above c) (b : G.Above d)
    (hu : u ∈ I) (hv : v ∈ I)
    (hc : c.height u = L) (hd : d.height v = L)
    (cl : G.Clear (c.point u)) (dl : G.Clear (d.point v))
    (eq : G.proj (c.point u) = G.proj (d.point v)) :
    (0 ≤ (G.proj (c.point u)).im → c.a = d.a) ∧
    ((G.proj (c.point u)).im ≤ 0 → c.b = d.b) := by
  have meet := radial_unique c d
    ((show c.value G.O ≤ G.low from a).trans_lt low)
    ((show d.value G.O ≤ G.low from b).trans_lt low) hu hv hc hd (cl.injective dl eq)
  have sup : d.value (c.point u) = c.height u := by rw [meet,d.exposed,hc,hd]
  have no_ab : c.a ≠ d.b := fun m => (pos.pos.trans_le (m.symm ▸ other.neg.le)).false
  have no_ba : c.b ≠ d.a := fun m => (other.pos.trans_le (m ▸ pos.neg.le)).false
  rcases hu.1.eq_or_lt with rfl|p
  · simp only [Chord.point,zero_smul,add_zero,sub_zero,one_smul,Chord.height,zero_mul,one_mul]
      at sup cl ⊢
    exact ⟨fun _ => (d.exhaustive _ c.ha sup).resolve_right no_ab,
      fun t => (pos.pos.not_ge (cl.sign.2.1.mp t)).elim⟩
  rcases hu.2.eq_or_lt with rfl|q
  · simp only [Chord.point,zero_smul,zero_add,sub_self,one_smul,Chord.height,zero_mul,one_mul]
      at sup cl ⊢
    exact ⟨fun t => (pos.neg.not_ge (cl.sign.1.mp t)).elim,
      fun _ => (d.exhaustive _ c.hb sup).resolve_left no_ba⟩
  obtain ⟨l,r⟩ := (c.equal_chords d ⟨p,q⟩ sup).resolve_right (fun k => no_ab k.1)
  exact ⟨fun _ => l,fun _ => r⟩

end Gate

end Voronoi.Log
