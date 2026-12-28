import Frames.Join

/-! A transversal design of width four, with at most one extra group. -/
namespace Frames
open Fintype
namespace FourColumns
variable {G X U : Type}
abbrev Target (X U : Type) := (Fin 4 × X) ⊕ U

def onRow (s : Square X) (t : X × X) : Slot (Fin 4) G → Slot (Target X U) G :=
  fun x => (.inl (x.1,s.col t x.1),x.2)

def onGroup (z : Fin 4) : Slot (X ⊕ U) G → Slot (Target X U) G
  | (.inl u,j) => (.inl (z,u),j)
  | (.inr u,j) => (.inr u,j)

variable [Fintype X] [Fintype U] [Fintype G]
variable (s : Square X) (d : Plan (Fin 4) G) (f : Plan (X ⊕ U) G)
def both : Patch (Target X U) G :=
  (Patch.join fun t => Patch.push d (onRow s t)).append
    (Patch.join fun z => Patch.push f (onGroup z))

theorem covered [Subsingleton U] (x y : Slot (Target X U) G) (ne : x.1 ≠ y.1) :
    (both s d f).covers x y := by
  rcases x with ⟨⟨⟨z,u⟩⟩|⟨a⟩,i⟩ <;> rcases y with ⟨⟨⟨w,v⟩⟩|⟨b⟩,j⟩
  · by_cases eq : z = w
    · subst w
      apply Patch.right
      apply Patch.joinCovers z
      refine Patch.onImage f (onGroup z) (.inl u,i) (.inl v,j) ?_
      intro h
      exact ne (congrArg (fun c => (onGroup z (c,i)).1) h)
    obtain ⟨t,⟨h,k⟩,_⟩ := s.pair z w eq u v
    apply Patch.left
    apply Patch.joinCovers t
    have done := Patch.onImage d (onRow (U:=U) s t) (z,i) (w,j) eq
    simpa only [onRow,h,k] using done
  · apply Patch.right
    apply Patch.joinCovers z
    exact Patch.onImage f (onGroup z) (.inl u,i) (.inr b,j) (by simp)
  · apply Patch.right
    apply Patch.joinCovers w
    exact Patch.onImage f (onGroup w) (.inr a,i) (.inl v,j) (by simp)
  · exact (ne (congrArg Sum.inr (Subsingleton.elim a b))).elim

theorem size (one : card U ≤ 1) :
    card (both s d f).B * 3 + 2 * card G ^ 2 * card (Target X U) =
      2 * card G ^ 2 * card (Target X U) ^ 2 := by
  change card ((Σ _ : X × X, d.B) ⊕ (Σ _ : Fin 4, f.B))*3 + _ = _
  have hx := congrArg (card X ^ 2 * ·) d.num
  have hy := congrArg (4 * ·) f.num
  simp only [Target,card_sum,card_sigma,Finset.sum_const,Finset.card_univ,smul_eq_mul,
    card_prod,card_fin,mul_add] at hx hy ⊢
  rcases (show card U=0 ∨ card U=1 by omega) with e|e <;>
    rw [e] at hy ⊢ <;> ring_nf at hx hy ⊢ <;> omega
end FourColumns

theorem Family.columns {g q a : ℕ} [NeZero q] (ok : q=4 ∨ q%2=1)
    (one : a ≤ 1) (h : Family g 4) (f : Family g (q+a)) : Family g (4*q+a) := by
  obtain ⟨d⟩ := h
  obtain ⟨b⟩ := f
  let _ : Subsingleton (Fin a) := ⟨by intro i j; omega⟩
  let z := b.toGroups (Fin q ⊕ Fin a) (by simp)
  let s := Square.standard q ok
  exact ((FourColumns.both s d z).toPlan (FourColumns.size s d z (by simpa using one))
    (FourColumns.covered s d z)).asFamily (card_fin g) (by simp [FourColumns.Target])
end Frames
