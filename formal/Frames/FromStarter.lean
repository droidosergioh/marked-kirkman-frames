import Frames.Plan
import Frames.Cert

namespace Frames.Relative
open Fintype Function
variable {G : Type} [AddCommGroup G] {l k : ℕ} (d : Relative l k G)

abbrev baseIdx (l : ℕ) := Fin (3*l) ⊕ Fin l

def row (a : G) : baseIdx l → Tri (Bool × G)
  | .inl i => tri (false,d.s i + d.t i + a) (true,d.s i + a) (true,d.t i + a)
  | .inr i => fun j => (false,d.triple i j + a)

theorem markedRow (a : G) (i : baseIdx l) :
    MarkedTriple (fun v => v.1 = false) (d.row a i) := by
  rcases i with i|i
  · intro j k u ne hj hk
    have test (w : Fin 3) : (d.row a (.inl i) w).1 = false → w = 0 := by
      fin_cases w <;> simp [row,tri]
    exact (ne ((test j hj).trans (test k hk).symm)).elim
  · exact fun _ _ _ _ _ _ => rfl

theorem hitsInRow (a : G) (x : Bool × G) (h : ¬ ∃ j, x.2-a = d.h j) :
    ∃ i j, d.row a i j = x := by
  rcases x with ⟨_|_,x⟩
  · rcases d.upper _ h with ⟨i,hi⟩|⟨i,j,hj⟩
    · exact ⟨.inl i,0,Prod.ext rfl (sub_eq_iff_eq_add.mp hi.symm).symm⟩
    · exact ⟨.inr i,j,Prod.ext rfl (sub_eq_iff_eq_add.mp hj.symm).symm⟩
  · obtain ⟨i,hi|hi⟩ := d.endpoints _ h
    · exact ⟨.inl i,1,Prod.ext rfl (sub_eq_iff_eq_add.mp hi.symm).symm⟩
    · exact ⟨.inl i,2,Prod.ext rfl (sub_eq_iff_eq_add.mp hi.symm).symm⟩

def rowTogether (x y : Bool × G) : Prop :=
  ∃ a i j k, d.row a i j = x ∧ d.row a i k = y

theorem twoColours (x y : G) (h : ¬ ∃ j, x-y = d.h j) :
    d.rowTogether (false,x) (true,y) := by
  obtain ⟨i,hi|hi⟩ := d.endpoints _ h
  · refine ⟨y-d.t i,.inl i,0,2,Prod.ext rfl ?_,Prod.ext rfl (add_sub_cancel _ _)⟩
    change d.s i + d.t i + (y-d.t i) = x
    rw [hi]; abel
  · refine ⟨y-d.s i,.inl i,0,1,Prod.ext rfl ?_,Prod.ext rfl (add_sub_cancel _ _)⟩
    change d.s i + d.t i + (y-d.s i) = x
    rw [hi]; abel

theorem rowPairs (x y : Bool × G) (h : ¬ ∃ j, x.2-y.2 = d.h j) : d.rowTogether x y := by
  rcases x with ⟨_|_,x⟩ <;> rcases y with ⟨_|_,y⟩
  · obtain ⟨i,j,k,hjk⟩ := d.upperDiff _ h
    refine ⟨y-d.triple i k,.inr i,j,k,Prod.ext rfl ?_,Prod.ext rfl (add_sub_cancel _ _)⟩
    change d.triple i j + (y-d.triple i k) = x
    calc
      _ = d.triple i j - d.triple i k + y := by abel
      _ = x := by rw [hjk,sub_add_cancel]
  · exact d.twoColours x y h
  · have hh : ¬ ∃ j, y-x = d.h j := by
      rintro ⟨j,hj⟩
      exact h ⟨-j,by rw [map_neg,← hj,neg_sub]⟩
    obtain ⟨a,i,j,k,hj,hk⟩ := d.twoColours y x hh
    exact ⟨a,i,k,j,hk,hj⟩
  · obtain ⟨i,hi|hi⟩ := d.lowerDiff _ h
    · refine ⟨y-d.t i,.inl i,1,2,Prod.ext rfl ?_,Prod.ext rfl (add_sub_cancel _ _)⟩
      change d.s i + (y-d.t i) = x
      calc
        _ = d.s i - d.t i + y := by abel
        _ = x := by rw [hi, sub_add_cancel]
    · refine ⟨y-d.s i,.inl i,2,1,Prod.ext rfl ?_,Prod.ext rfl (add_sub_cancel _ _)⟩
      change d.t i + (y-d.s i) = x
      calc
        _ = d.t i - d.s i + y := by abel
        _ = x := by rw [hi, sub_add_cancel]

include d in
theorem frame [Fintype G] {m : ℕ} {L : Type} [Fintype L]
    (e : Slot (Fin m) L ≃ G) (sz : 6*l + card L = card G)
    (far : ∀ x y, x.1 ≠ y.1 → ¬ ∃ j, e x - e y = d.h j) :
    Nonempty (Plan (Fin m) L) := by
  let f := e
  let p := fun w : G × baseIdx l => fun k : Fin 3 =>
    ((d.row w.1 w.2 k).1,e.symm (d.row w.1 w.2 k).2)
  refine ⟨{ B := G × baseIdx l, r := fun b => e.symm b.1, p := p, num := ?_,
            mark := fun b => d.markedRow b.1 b.2, points := ?_, pairs := ?_ }⟩
  · have cnt := (card_congr e).symm
    rw [card_prod,card_fin] at cnt
    simp only [baseIdx,card_prod,card_sum,card_fin]
    calc
      _ = 2 * card G * (6*l + card L) := by rw [cnt]; ring
      _ = _ := by rw [sz,cnt]; ring

  · rintro c ⟨a,x⟩ ne
    obtain ⟨i,j,hj⟩ := d.hitsInRow (f c) (a,f x) (far x c (Ne.symm ne))
    refine ⟨(f c,i),j,e.symm_apply_apply c,?_⟩
    change ((d.row (f c) i j).1,e.symm (d.row (f c) i j).2) = _
    rw [hj]
    exact Prod.ext rfl (e.symm_apply_apply x)
  · rintro ⟨a,x⟩ ⟨b,y⟩ ne
    obtain ⟨z,i,j,k,hj,hk⟩ := d.rowPairs (a,f x) (b,f y) (far x y ne)
    refine ⟨(z,i),j,k,?_,?_⟩
    · change ((d.row z i j).1,e.symm (d.row z i j).2) = _
      rw [hj]
      exact Prod.ext rfl (e.symm_apply_apply x)
    · change ((d.row z i k).1,e.symm (d.row z i k).2) = _
      rw [hk]
      exact Prod.ext rfl (e.symm_apply_apply y)

end Frames.Relative

namespace Frames.Cyclic
open Fintype Function

theorem certifyOne {l : ℕ} {c : Columns} (ok : oneGood l c) : F1 (6*l+1) := by
  let m := 6*l+1
  let e : Slot (Fin m) Unit ≃ ZMod m := equivOfCardEq (by simp [Slot,ZMod.card])
  refine (zeroSeed ok).frame e (by simp [ZMod.card]) ?_
  rintro x y ne ⟨j,hj⟩
  have eq : e x - e y = 0 := hj
  exact ne (congrArg Prod.fst (e.injective (sub_eq_zero.mp eq)))

end Frames.Cyclic
