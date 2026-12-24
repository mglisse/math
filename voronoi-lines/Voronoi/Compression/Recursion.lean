import Voronoi.Compression.Degree

/-!
# Compressing several times
-/

namespace Voronoi.Compression

open Finset Log Log.Cut Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {P : α → α → Prop} {a : Bool} {e f g x y z : α}
variable {C : ι → α → α → Prop} {U W : Finset ι}
variable {L R : Bool → α → α} {Y : ι → Track α}
variable {N B A : ℕ}

def depth : ℕ → ℕ
  | 0 => 0
  | r+1 => 2*(depth r+4)

def sample : ℕ → ℕ
  | 0 => 396
  | r+1 => 3*sample r

def colors (r : ℕ) := Fintype.card (Palette (depth r+4))

def layers (k : ℕ) : ℕ → ℕ
  | 0 => k
  | r+1 => colors r * (36*36 * layers k r)

def total (b : ℕ) : ℕ → ℕ → ℕ
  | 0, M => (M+1)^b
  | r+1, M =>
    2^b * colors r * expand b (expand b (65 + total b r (smaller (depth r+4) M)))

theorem enough (r : ℕ) : 396 ≤ sample r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [sample]; omega

theorem layers_le (k r : ℕ) : k ≤ layers k r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    rw [layers]
    have p : 0 < colors r := Fintype.card_pos
    exact ih.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 36*36)).trans
      (Nat.le_mul_of_pos_left _ p))

variable [Fintype ι]

theorem count (u : Tournament C) (v : Tested V E W (sample r) k C Y (depth r) M)
    (many : layers k r < W.card) : ThinAt V E (total (Fintype.card ι) r M) := by
  induction r generalizing E W C Y M with
  | zero => exact degree v many (by decide) u
  | succ r ih =>
    rw [total]
    rw [layers] at many
    refine one_color (fun e i => paint (depth r+4) M (Y i) e)
      (n:=36*36*layers k r) many ?_
    intro G sub U uw h c d
    refine references (W:=U) u ?_
    intro F Z zu size L R s t
    have grow : layers k r < Z.card := by omega
    by_cases small : ThinAt V F 65
    · exact Thin.mono small (Nat.le_add_right ..)
    have room := enough (r+1)
    rw [sample,depth] at v
    obtain ⟨B,X,ord,p⟩ := next_stage u (v.sub sub (zu.trans uw) le_rfl)
      ((layers_le k r).trans_lt grow) room (show depth r+4 ≤ depth r+4 from le_rfl)
      (fun e m _ z => d e m _ (zu z)) s t small
    exact Thin.mono (ih ord p grow) (Nat.le_add_left ..)

end
end Voronoi.Compression
