import Frames.Grid
import Frames.Basis
import Mathlib.Algebra.BigOperators.Fin

namespace Frames.Truncate
open Function Fintype
variable {q r s : ℕ}

def size (q r s : ℕ) (i : Fin 6) := if i.val < 4 then q else if i.val = 4 then r else s
abbrev A (q r s : ℕ) (i : Fin 6) := Fin (size q r s i)

theorem cardinal (q r s : ℕ) : card (Sigma (A q r s)) = 4*q+r+s := by
  rw [card_sigma]
  have c (z : Fin 6) : card (A q r s z) = size q r s z := card_fin _
  simp [c,Fin.sum_univ_succ,size]
  ring

theorem upper (hr : r ≤ q) (hs : s ≤ q) (i : Fin 6) : size q r s i ≤ q := by
  unfold size
  split_ifs <;> omega

variable (d : Grid (Fin q))
abbrev Block (d : Grid (Fin q)) (r s : ℕ) (t : Fin q × Fin q) :=
  {i : Fin 6 // (d.col t i).val < size q r s i}

def place (t : Fin q × Fin q) (i : Block d r s t) : Sigma (A q r s) :=
  ⟨i.val,⟨(d.col t i.val).val,i.property⟩⟩

theorem occurrence (hr : r ≤ q) (hs : s ≤ q) (t : Fin q × Fin q) (x : Sigma (A q r s)) :
    (∃ i : Block d r s t, place d t i = x) ↔
      d.col t x.1 = x.2.castLE (upper hr hs x.1) := by
  constructor
  · rintro ⟨i,rfl⟩
    exact Fin.ext rfl
  · rintro h
    rcases x with ⟨i,x⟩
    change d.col t i = x.castLE _ at h
    have e : (d.col t i).val = x.val := congrArg Fin.val h
    refine ⟨⟨i,by rw [e]; exact x.isLt⟩,?_⟩
    exact congrArg (Sigma.mk i) (Fin.ext e)

def master (hr : r ≤ q) (hs : s ≤ q) : Master (A q r s) (Fin q × Fin q) where
  W := Block d r s
  place := place d
  diff _ _ _ ne eq := ne (Subtype.ext eq)
  blocks := by
    intro x y ne
    simp only [occurrence d hr hs]
    exact d.pair _ _ ne _ _

theorem between (t : Fin q × Fin q) (r s : ℕ) :
    4 ≤ card (Block d r s t) ∧ card (Block d r s t) ≤ 6 := by
  let f : Fin 4 → Block d r s t := fun i =>
    ⟨i.castLE (by decide), by
      have hh : (i.castLE (show 4 ≤ 6 by decide)).val < 4 := i.isLt
      simp only [size,hh,↓reduceIte]
      exact (d.col t _).isLt⟩
  have inj : Injective f := by
    intro i j h
    exact Fin.ext (congrArg (fun z => z.val.val) h)
  exact ⟨(card_fin 4).symm.le.trans (card_le_of_injective f inj),
    (card_le_of_injective _ Subtype.val_injective).trans (card_fin 6).le⟩

include d in
theorem grow (K L : Type) [Fintype K] [Fintype L] (width : card K*card L=6)
    (hr : r ≤ q) (hs : s ≤ q)
    (fq : Nonempty (Plan (Fin (card K*q+1)) L))
    (fr : Nonempty (Plan (Fin (card K*r+1)) L))
    (fs : Nonempty (Plan (Fin (card K*s+1)) L)) :
    Nonempty (Plan (Fin (card K*(4*q+r+s)+1)) L) := by
  rw [← cardinal]
  apply (master d hr hs).inductionStep K L width
  · intro t
    obtain ⟨lo,hi⟩ := between d t r s
    exact Basis.largerGroups _ lo hi
  · intro z
    rw [show card (A q r s z) = size q r s z from card_fin _]
    have t : size q r s z = q ∨ size q r s z = r ∨ size q r s z = s := by
      unfold size
      split_ifs <;> simp
    rcases t with e|e|e <;> rw [e] <;> assumption

include d in
theorem build (hr : r ≤ q) (hs : s ≤ q)
    (fq : F3 (2*q+1)) (fr : F3 (2*r+1)) (fs : F3 (2*s+1)) :
    F3 (2*(4*q+r+s)+1) := by
  have g := grow d Bool J (by simp [J,ZMod.card]) hr hs
  simp only [Fintype.card_bool] at g
  exact g fq fr fs

end Frames.Truncate
