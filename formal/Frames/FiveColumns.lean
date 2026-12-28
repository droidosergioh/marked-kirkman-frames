import Frames.Growth

/-! Drop the last column of a transversal design of width six over
seven points. Use the resulting rows and the five groups without
adjoining another group. -/
namespace Frames
open Fintype
namespace FiveColumns
variable {G : Type}
abbrev Target := Fin 5 × Fin 7

def onRow (s : Grid (Fin 7)) (t : Fin 7 × Fin 7) : Slot (Fin 5) G → Slot Target G :=
  fun x => ((x.1,s.col t x.1.castSucc),x.2)

def onGroup (z : Fin 5) : Slot (Fin 7) G → Slot Target G :=
  fun x => ((z,x.1),x.2)

variable [Fintype G]
variable (s : Grid (Fin 7)) (d : Plan (Fin 5) G) (f : Plan (Fin 7) G)
def both : Patch Target G :=
  (Patch.join fun t => Patch.push d (onRow s t)).append
    (Patch.join fun z => Patch.push f (onGroup z))

theorem covered (x y : Slot Target G) (ne : x.1 ≠ y.1) :
    (both s d f).covers x y := by
  rcases x with ⟨⟨z,u⟩,i⟩
  rcases y with ⟨⟨w,v⟩,j⟩
  by_cases eq : z = w
  · subst w
    apply Patch.right
    apply Patch.joinCovers z
    refine Patch.onImage f (onGroup z) (u,i) (v,j) ?_
    intro h
    exact ne (congrArg (fun c => (onGroup z (c,i)).1) h)
  have different : z.castSucc ≠ w.castSucc := by simpa using eq
  obtain ⟨t,⟨h,k⟩,_⟩ := s.pair _ _ different u v
  apply Patch.left
  apply Patch.joinCovers t
  have done := Patch.onImage d (onRow s t) (z,i) (w,j) eq
  simpa only [onRow,h,k] using done

theorem size :
    card (both s d f).B * 3 + 2 * card G ^ 2 * card Target =
      2 * card G ^ 2 * card Target ^ 2 := by
  change card ((Σ _ : Fin 7 × Fin 7, d.B) ⊕ (Σ _ : Fin 5, f.B))*3 + _ = _
  have hx := congrArg (49 * ·) d.num
  have hy := congrArg (5 * ·) f.num
  simp only [Target,card_sum,card_sigma,Finset.sum_const,Finset.card_univ,smul_eq_mul,
    card_prod,card_fin,mul_add] at hx hy ⊢
  ring_nf at hx hy ⊢
  omega
end FiveColumns

theorem Family.fiveColumns {g : ℕ} (h : Family g 5) (k : Family g 7) :
    Family g 35 := by
  obtain ⟨d⟩ := h
  obtain ⟨f⟩ := k
  let s := Grid.standard 7 (by decide)
  exact ((FiveColumns.both s d f).toPlan (FiveColumns.size s d f)
    (FiveColumns.covered s d f)).asFamily (card_fin g) (by simp [FiveColumns.Target])

end Frames
